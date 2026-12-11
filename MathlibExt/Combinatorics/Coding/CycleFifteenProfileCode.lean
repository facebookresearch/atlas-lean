/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ShannonBounds/BaseC15Data.lean` (shannon-capacity-lean,
https://github.com/spectra-research/shannon-capacity-lean, revision
`aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65`): the 2842-word data and three private pairs,
reindexed and packed below. Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam.
All rights reserved. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/

module

public import MathlibExt.Combinatorics.Coding.CycleProfileAmplification
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A Shannon code on the fifteen-cycle in dimension 4096

The starting code has 2842 words of length four. Its auxiliary code is a translate, so one
independence certificate serves for both sets. To check it, store base-15 digits at base-29
strides in a bitset for each final digit. Confusable words must be separated by one of a finite
list of integer shifts. The kernel checks that bits in confusable slabs never overlap at a shift
that would identify distinct words.
The remaining checks involve only the three private pairs. Ten profile squarings amplify this
certificate without enumerating the final code.

Mathematical source: P. Buys, S. Polak and J. Zuiddam, *Lean-verified lower bounds for the
Shannon capacity of odd cycles*, arXiv:2607.29681v1, §2, Theorem 1, and §3, “The cycle $C_{15}$”.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

open MathlibExt.Combinatorics.Coding.CycleGraphCode

/-- **One-block BPZ profile of the fifteen-cycle.** The one-block BPZ profile of the
fifteen-cycle is the BPZ profile with code coordinate $2842$, pairs coordinate $3$, auxiliary
coordinate $2842$ and neutral coordinate $2833$.

BPZ describe it as their one-block four-dimensional fifteen-cycle profile.

Source: Buys, Polak and Zuiddam,
[arXiv:2607.29681v1, §3, "The cycle $C_{15}$", p. 3](https://arxiv.org/pdf/2607.29681v1#page=3). -/
def bpzC15Pi1 : BPZProfile := ⟨2842, 3, 2842, 2833⟩

/-- **BPZ profile of the fifteen-cycle after ten squarings.** Let $\pi_1$ be the one-block BPZ
profile of the fifteen-cycle, and let $\star$ be the BPZ profile product. Set $\sigma_0 = \pi_1$
and $\sigma_{k+1} = \sigma_k \star \sigma_k$. This profile is $\sigma_{10}$, the result of
squaring $\pi_1$ ten times.

This is the final profile of BPZ's fifteen-cycle construction.

Source: Buys, Polak and Zuiddam,
[arXiv:2607.29681v1, §3, "The cycle $C_{15}$", p. 3](https://arxiv.org/pdf/2607.29681v1#page=3). -/
def bpzC15Pi1024 : BPZProfile := bpzProfileSquareIter 10 bpzC15Pi1

namespace Fifteen

-- Sixteen base-15 word numbers per row, occupying 16 bits each, least significant first.
-- Place the 2833 neutral preimages first, followed by six labelled preimages and the parents.
private def rows : Array ℕ := #[
  0x1350117011500f600d900b9009a0098007a0068005b00560049003800190017,
  0x22a021d0218020b01fa01db01d901b801b60198019601770175015901560154,
  0x341033f0321031f030002e102df02ce02c102af029b027d027b025c025a023c,
  0x489046a04680454043604340415040403e503e303c403a603a4038503710360,
  0x5af059e059c057d056c055f054d052a0528050a04fa04f804d904c804a904a7,
  0x6d206c506b306b1069206740672066206600642060f060d05ef05ed05ce05bc,
  0x7e707c807c607a80789078707750768075707380736072507180704070206e3,
  0x91008f108ef08d108bd08bb08ab088d088b086c084b082d082b080c07fb07ee,
  0xa1309f709f509f309d409b609b409930991097f09720961094f09420930092e,
  0xb1c0b1a0afb0af90ada0abc0aba0ab70a9b0a990a760a570a550a370a350a16,
  0xc820c630c400c3e0c1f0c1d0bff0bde0bbf0bbd0b9f0b800b7e0b5b0b590b3a,
  0xd6f0d510d4f0d3d0d300d250d230d050d030ce40ce20cc60cc30cc10ca20c84,
  0xe8e0e8c0e6d0e4e0e4c0e3b0e2e0e1c0dff0dea0de10ddf0dc00daf0d900d8e,
  0xfc10fa30fa10f820f710f520f500f310f130f110eff0ef20ede0ecd0eae0eac,
  0x10ea10d910cc10ba1097109510771067106510461035101610140ff60fd70fd5,
  0x121e11ff11e111df11cf11cd11af117c117a115c115a113b1129111c110b1109,
  0x131512f612f412e212d512c412a512a3129212851271126f1250123f12321220,
  0x143e142a1428141813fa13f813d913b8139a139813791368135b135413351333,
  0x1560154115231521150014fe14ec14df14ce14bc14af149d149b147d145e145c,
  0x166616471629162716241608160615e315c415c215a415a21583158015641562,
  0x179c178a177d176c174b172c172a170c16ed16eb16c816c616a7168916871668,
  0x18a61893189118721870185118401833182e1821180f17f117ef17d017ae17ac,
  0x19b919a8199b1989197619571955193619341916190418f718e518e318c518b3,
  0x1ad41ac71ab61ab41a951a841a771a651a4b1a3a1a1b1a1919fb19f919da19bb,
  0x1c041c021be41bd41bd21bb31ba21b831b811b631b441b421b251b071b051ae6,
  0x1d3c1d3a1d1c1ce91ce71cc91cc71ca81c961c891c781c761c571c461c391c27,
  0x1e4f1e421e311e121e101dff1df21dde1dbd1dac1d9f1d8d1d8b1d6c1d4e1d4c,
  0x1f851f671f651f461f251f071f051ee61ed51ec81ec11ea21ea01e821e631e61,
  0x208e206d206b2059204c203b2029201c200a20081fea1fcb1fc91fab1f971f95,
  0x219421912175217321502131212f2111210f20f020ed20d120cf20cd20ae2090,
  0x22d922b8229922972279225a225822352233221421f621f421d521d321b42196,
  0x23df23dd23be23ad23a0239b238e237c235e235c233d231b2319230922f722ea,
  0x24f624e324c424c224a324a124832471246424522450243224202413240023fe,
  0x260b25ed25eb25d925cc25b825a7258825862568256625472528252625152508,
  0x2741273f2720270f26f026ee26d026b126af269b267d267b265c264b262c262a,
  0x286c2856284d284b282d280c27fa27ed27dc27bd27bb27aa279d2771276f2751,
  0x297d296c295f294b2949292a2919290c28fa28f828d928bb28b928a928a72889,
  0x2a922a742a722a532a422a352a2e2a0f2a0d29ef29d029ce29bc29af299e297f,
  0x2bb92ba82b962b892b772b752b572b382b362b182b042b022af22ad42ad22ab3,
  0x2cbd2c9e2c9c2c7e2c7c2c5d2c5a2c3e2c3c2c3a2c1b2bfd2bfb2bda2bd82bc6,
  0x2de62dc72dc52da22da02d812d632d612d422d402d212d032d012cfe2ce22ce0,
  0x2f0d2f082efb2ee92ecb2ec92eaa2e882e862e762e642e572e462e252e062e04,
  0x3010300e2ff02fde2fd12fbf2fbd2f9f2f8d2f802f6d2f6b2f4c2f4a2f2b2f1a,
  0x31393125311430f530f330d530d330b43095309330823075306330503031302f,
  0x325d325b323d321e321c320831ea31e831c931b8319931973178315a31583146,
  0x33823370336333523350333133203313330132de32dc32be32ae32ac328d327c,
  0x34b6349734863479346734653446342834263416341433f633c333c133a333a1,
  0x35af35a235833571356435533541353d353435223520350234e334e134c334b8,
  0x36e436e236c436a536a336853671366f365f3641363f362035ff35e135df35c0,
  0x37e937ca37c737ab37a937a73788376a376837473745373337263715370336f6,
  0x390d38ee38d038ce38af38ad388e3870386e386b384f384d382a380b380937eb,
  0x3a383a363a1739f539f339e339d139c439b3399239733971395339343932390f,
  0x3b3e3b2c3b2a3b0c3afa3aed3ada3ad83ab93ab73a983a873a7a3a753a683a56,
  0x3c603c423c403c213c023c003bef3be23bd03bbd3b9e3b9c3b7d3b7b3b5d3b4b,
  0x3d893d753d573d553d363d253d063d043ce53cc73cc53cb33ca63c923c813c62,
  0x3ebd3e9e3e8d3e803e6e3e4b3e493e2b3e1b3e193dfa3de93dca3dc83daa3d8b,
  0x3fd43fd23fb33f953f933f833f813f633f303f2e3f103f0e3eef3edd3ed03ebf,
  0x40e740c940aa40a840964089407840594057404640394025402340043ff33fe6,
  0x41fa41f841de41dc41cc41ae41ac418d416c414e414c412d411c410f410840e9,
  0x4316431442f542d742d542ba42b842b442994279425a42584239421b42194216,
  0x441c441a43fb43dd43db43d843bc43ba43974378437643584356433743344318,
  0x45604550453e4531452044ff44e044de44c044a1449f447c447a445b443d443b,
  0x4667465a4647464546264624460545f445e745e245d545c345a545a345844562,
  0x476f476d475c474f473d472a470b470946ea46e846ca46b846ab469946974679,
  0x48a34892487348714852483448324820481347ff47ee47cf47cd47af47ad478e,
  0x49db49b849b64998498849864967495649374935491748f848f648e248c448c2,
  0x4b004af04aee4ad04a9d4a9b4a7d4a7b4a5c4a4a4a3d4a2c4a2a4a0b49fa49ed,
  0x4c034bf64be54bc64bc44bb34ba64b924b904b714b604b534b414b3f4b204b02,
  0x4d394d1b4d194cfa4cd94cbb4cb94c9a4c894c7c4c754c564c544c364c174c15,
  0x4e424e214e1f4e0d4e004def4ddd4dd04dbe4dbc4d9e4d7f4d7d4d5f4d4b4d49,
  0x4f604f414f3f4f204f044ee54ee34ec54ec34ea44ea14e854e834e814e624e44,
  0x508d506c504d504b502d500e500c4ff04fd14fcf4fb14faa4f9f4f924f804f7e,
  0x51935191517251615154514f514251305112511050f150cf50cd50bd50ab509e,
  0x52aa529752785276525752555237522552185206520451e651d451c751b451b2,
  0x53a1539f538d5380536d536b534c533a532d531c531a52fb52dc52da52c952bc,
  0x54f354d554d354b4549554935475546354505431542f541053f053de53d153bf,
  0x55fa55e855db55c955b855ab559955975578555a5558553755265524550554f5,
  0x570456ff56fd56df56c056be569f569d567f566d5660565d565b563d561a55fc,
  0x5826580757e957e757e257c457c257a357845782576457625743572457225720,
  0x593b592e592a591d590b58ec58ea58cc58a958a7588958865879586758475828,
  0x5a535a515a325a305a1159f359f159e159df59c059af598e598c596e596c594d,
  0x5b795b665b475b455b275b155b085af65af45ad65ab75ab55aa35a965a835a71,
  0x5c865c795c745c675c555c3c5c3a5c2a5c0c5c0a5beb5bca5bb95bac5b9a5b7b,
  0x5da45d925d855d745d725d535d345d325d185d165d125cf75cd75cb85cb65c97,
  0x5eb95e9b5e995e7a5e785e595e485e3b5e365e295e175df55dd65dd45dc35db6,
  0x60015fe25fbf5fbd5f9e5f9c5f7e5f5d5f3e5f3c5f1e5eff5efd5efa5eda5ed8,
  0x610460f760e660c760c560a460a2608460826063606160456042604060216003,
  0x620d620b61ec61cd61cb61ba61ad619b61876169616761486146612861166109,
  0x63226320630162f062d162cf62b062926290627e6271626a625d624c622d622b,
  0x6469645864396416641463f663e663e463c563b4639563936375635663546340,
  0x657e6560655e654e654c652d651c64fb64f964db64d964ba64a8649b648a6488,
  0x669466826675666366616643662466226610660365f065de65c065be659f659d,
  0x67bc67a967a76797677967776758673767266719670766e866e666d366b466b2,
  0x68df68c068a1689f688c687f686d686b684d683b682e681c681a67fc67dd67db,
  0x69f069ed69eb69cc69ae69ac698d69626943694169306923691168ff68f268e1,
  0x6b0b6b096aeb6aca6aab6aa96a8b6a6c6a6a6a676a4d6a2f6a2d6a0e6a0c6a08,
  0x6c326c116c0f6bf16bef6bd06bce6bb26baf6bad6b8e6b706b6e6b4f6b2c6b2a,
  0x6d386d276d1a6d086cf46cd66cd46cb56cb36c956c836c766c716c646c536c34,
  0x6e3e6e3c6e1d6dff6dfd6deb6dde6dd76dca6db96d9a6d986d7a6d786d596d3a,
  0x6f816f636f536f516f326f216f026f006ee26ec36ec16ead6e8f6e8d6e6e6e5d,
  0x70b9709a708970687066704870467027701570086ff76ff56fd66fc56fa66f83,
  0x71ce71b07191718f717d7170715d714b712d712b710c710a70eb70cd70cb70bb,
  0x72e672e472c572a47293728672747255725372407221721f720171ef71e271d0,
  0x73f973ec73da73d873ba73a8739b738973877369734a73487329731673147304,
  0x7510750374f174cf74b074ae749d7490747e746c745f744e744c742d740e740c,
  0x7618761675f875d975d775d475b475b275937575757375547552753375227515,
  0x7764774377257723770476e576e376d276c576b3769976977678767676587637,
  0x78617843784178227820780277f077e377de77d177c077a1779f7782777e7775,
  0x796a7958794b7944793779267907790578e778e578c678a778a5789478877875,
  0x7a9f7a8e7a6f7a6d7a4f7a307a2e7a1a79fc79fa79db79ca79ab79a9798a796c,
  0x7bd37bb57bb37b947b827b757b647b627b437b327b137af07aee7ad07ac07abe,
  0x7cea7cdd7cca7cb87c9a7c987c797c777c587c3a7c387c287c267c077bf67bd5,
  0x7e007df37de17dc27dc07dad7d8e7d8c7d6e7d5c7d4f7d3d7d3b7d1d7cfe7cfc,
  0x7f277f157f087ef67ef47ed67eb77eb57e967e837e817e717e537e517e327e11,
  0x801d801b800a7ffd7feb7fd97fcc7fbb7fb97f9a7f7b7f797f667f597f477f45,
  0x814481418121811f810080e280e080c180bf80a0808f8082807d8070805e803c,
  0x828982878268824a824882298206820481e581e381c581a48185818381658146,
  0x838d836f835d8350834b833e832d830e830c82eb82e982cb82c982aa82a8828c,
  0x849b8499847b8474846b8469844a8439841a841883fa83d983ce83b083ae838f,
  0x85da85bc859d859b858785698567854885378518851684f784d984d784c584b8,
  0x870186ef86e286d186cf86b0869f8680865d865b863d862d862b860c85fb85dc,
  0x88258807880587e687e487c587a787a587958793877487638742874087228720,
  0x892f892d891a88fb88f988db88c988bc88aa88a8888a886b88698857884a8837,
  0x8a638a618a438a248a228a0389f089ee89de89c089be899f897e896d8960894e,
  0x8b6a8b588b468b398b288b268b078ae88ae68ad38ac68ab48ab28a948a828a75,
  0x8c8c8c6d8c4f8c4d8c2e8c2c8c0d8bfc8bef8bea8bdd8bcb8ba98b8a8b888b77,
  0x8db78db58d968d738d718d528d508d328d118cf28cf08cd28cb38cb18cae8c8e,
  0x8ebd8eb88eab8e9a8e7b8e798e588e568e388e368e178e158df98df68df48dd5,
  0x8fdf8fc18fbf8fa08f818f7f8f6e8f618f4f8f3b8f1d8f1b8efc8efa8edc8eca,
  0x90f490d690d490b590a49085908390649046904490329025901e901190008fe1,
  0x921d920c91ed91e291e091c191b09191918f9170915291509140913e9120910a,
  0x935393519332931493129302930092af92ad928f928d926e925c924f923e923c,
  0x946894669448943694299417941593f793d893d693c493b793a4939293749372,
  0x9591958f9570955d955b954b952d952b950c94eb94da94cd94bb949c949a9487,
  0x96a696959693967496559653964096339621961f960195ef95e295d095ce95b0,
  0x97ba979b9799977a9769975c9757974a9738971696f796f596e496d796c596b3,
  0x98e098de98bf98bd989f987e985f985d983f9820981e981b97fb97f997da97bc,
  0x9a0799e899e699c599c399a599a3998499829966996399619942992499229903,
  0x9b0d9aee9aec9adb9ace9abc9aa89a8a9a889a699a679a499a379a2a9a259a18,
  0x9c229c119bf29bf09bd19bb39bb19b9f9b929b8b9b7e9b6d9b4e9b4c9b2e9b2c,
  0x9d5a9d379d359d179d079d059ce69cd59cb69cb49c969c779c759c619c439c41,
  0x9e969e789e769e579e469e1c9e1a9dfc9dfa9ddb9dc99dbc9dab9da99d8a9d79,
  0x9f969f949f829f759f649f459f439f329f259f089f069ef69ed89ed69ed29eb7,
  0xa0dda0caa0c8a0b8a09aa098a079a058a03aa038a019a0089ff49fd59fd39fb5,
  0xa200a1e1a1c2a1c0a1ada1a0a18ea18ca16ea15ca14fa13da13ba11da0fea0fc,
  0xa306a2e7a2d6a2c9a2c4a2b7a2a5a283a264a262a251a244a232a220a213a202,
  0xa42ca42aa40ca3eba3cca3caa3aca38da38ba388a368a366a347a329a327a308,
  0xa553a532a530a512a510a4f1a4efa4d3a4d0a4cea4afa491a48fa470a44da44b,
  0xa659a648a63ba629a615a5f7a5f5a5d6a5d4a5b6a5a4a597a592a585a574a555,
  0xa75fa75da73ea720a71ea70ca6ffa6f8a6eba6daa6bba6b9a69ba699a67aa65b,
  0xa8a2a884a874a872a853a842a823a821a803a7e4a7e2a7cea7b0a7aea78fa77e,
  0xa9daa9bca989a987a969a967a948a936a929a918a916a8f7a8e6a8d9a8c7a8a4,
  0xaad1aab2aab0aa9faa92aa7eaa7caa5daa4caa3faa2daa2baa0ca9eea9eca9dc,
  0xabddabcbabbeabadababab8cab6dab6bab61ab42ab40ab22ab03ab01aaefaae2,
  0xad0dacfbacf9acdbacc9acbcacaaaca8ac8aac6bac69ac4aac2eac0dabfcabef,
  0xae24ae12adf0add1adcfadbeadb1ad9fad8dad80ad6fad6dad4ead2fad2dad1a,
  0xaf39af37af19aefaaef8aed5aed3aeb4ae96ae94ae75ae73ae54ae43ae36ae31,
  0xb07db05eb05cb040b03db03bb01caffeaffcafddafbaafb8af99af97af79af58,
  0xb182b164b162b143b141b123b111b104b0ffb0f2b0e1b0c2b0c0b09fb09db07f,
  0xb28bb279b26cb265b258b247b228b226b208b206b1e7b1c8b1c6b1b5b1a8b196,
  0xb3c0b3afb390b38eb370b351b34fb33bb31db31bb2fcb2ebb2ccb2cab2abb28d,
  0xb4d6b4d4b4b5b4a3b496b485b483b464b453b446b434b411b40fb3f1b3e1b3df,
  0xb5ffb5ebb5e9b5cab5b9b5acb59ab598b579b55bb559b549b547b529b4f6b4f4,
  0xb714b712b6f3b6e2b6ceb6afb6adb68fb670b66eb65cb64fb63eb61fb61db60c,
  0xb848b836b829b817b815b7f7b7d8b7d6b7b7b7a4b7a2b792b774b772b753b732,
  0xb965b963b944b942b93eb924b903b8e4b8e2b8c4b8a5b8a3b887b87ab868b866,
  0xba86ba67ba65ba42ba40ba21ba03ba01b9e2b9e0b9c1b9b0b9a3b99eb991b97f,
  0xbbc9bbadbbaabba8bb89bb6bbb69bb4abb27bb25bb06bb04bae6bac5baa6baa4,
  0xbccfbcb0bcaebc90bc7ebc71bc6cbc5fbc4ebc2fbc2dbc0cbc0abbecbbeabbcb,
  0xbdd9bdd2bdc5bdb4bd95bd93bd75bd73bd54bd35bd33bd22bd15bd03bcefbcd1,
  0xbefdbefbbeddbebebebcbea8be8abe88be69be58be39be37be18bdfabdf8bde6,
  0xc022c010c003bff2bff0bfd1bfc0bfb3bfa1bf7ebf7cbf5ebf4ebf4cbf2dbf1c,
  0xc156c137c126c119c107c105c0e6c0c8c0c6c0b6c0b4c096c063c061c043c041,
  0xc24fc242c23bc21cc21ac1fcc1ddc1dbc1c9c1bcc1abc18cc18ac179c16cc158,
  0xc384c382c364c345c343c325c311c30fc2ffc2e1c2dfc2c0c29fc281c27fc260,
  0xc489c46ac467c44bc449c447c428c40ac408c3e7c3e5c3d3c3c6c3b5c3a3c396,
  0xc5adc58ec570c56ec54fc54dc52ec510c50ec50bc4efc4edc4cac4abc4a9c48b,
  0xb9819d6c0e0aaef592e192d01ddc0392037ec5af]

private def raw (i : Fin 2842) : ℕ := (rows[i.val / 16]! >>> (16 * (i.val % 16))) % 65536

private def digit (u k : ℕ) := u / 15 ^ k % 15
private def word (u : ℕ) (i : Fin 4) : ZMod 15 := (digit u i.val : ℕ)

-- Space consecutive digits 29 apart, so a signed difference in [-14,14] does not carry.
-- One occupied bit per word then permits checking all conflicts by intersecting shifted masks.
private def padded (u : ℕ) : ℕ :=
  digit u 0 + 29 * digit u 1 + 841 * digit u 2

private def steps : List ℤ := [-14, -1, 0, 1, 14]
private def gaps : List ℕ := steps.flatMap fun a ↦ steps.flatMap fun b ↦
  steps.map fun c ↦ (a + 29 * b + 841 * c).natAbs

private theorem single_gap : ∀ a b : Fin 15,
    (a.val : ZMod 15) - b.val ∈ ({-1, 0, 1} : Finset (ZMod 15)) →
      (a.val : ℤ) - b.val ∈ steps := by decide

private theorem gap_mem {u v : ℕ} (h : CycleWordsClose (word u) (word v)) :
    ((padded u : ℤ) - padded v).natAbs ∈ gaps := by
  have atDigit (i : Fin 4) := single_gap ⟨digit u i, Nat.mod_lt _ (by decide)⟩
    ⟨digit v i, Nat.mod_lt _ (by decide)⟩ (h i)
  refine List.mem_flatMap.mpr ⟨_, atDigit 0, List.mem_flatMap.mpr ⟨_, atDigit 1,
    List.mem_map.mpr ⟨_, atDigit 2, ?_⟩⟩⟩
  congr 1; dsimp [padded]; ring

private theorem no_overlap {m m' i j : ℕ} (hi : m.testBit i) (hj : m'.testBit j) (le : i ≤ j)
    (clear : m &&& (m' >>> (j - i)) = 0) : False := by
  have h := congrArg (fun v : ℕ ↦ v.testBit i) clear
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, show j - i + i = j by omega, hi, hj] at h
  simp at h

private theorem padded_inj {u v : ℕ} (hu : u < 50625) (hv : v < 50625)
    (e₃ : digit u 3 = digit v 3) (eq : padded u = padded v) :
    u = v := by
  have digits (x : ℕ) (hx : x < 50625) :
      x = digit x 0 + 15 * digit x 1 + 225 * digit x 2 + 3375 * digit x 3 := by
    simp [digit]; omega
  have lt (x j : ℕ) : digit x j < 15 := Nat.mod_lt _ (by decide)
  have hu₀ := lt u 0; have hu₁ := lt u 1; have hu₂ := lt u 2
  have hv₀ := lt v 0; have hv₁ := lt v 1; have hv₂ := lt v 2
  change digit u 0 + 29 * digit u 1 + 841 * digit u 2 =
    digit v 0 + 29 * digit v 1 + 841 * digit v 2 at eq
  have e₂ : digit u 2 = digit v 2 := by omega
  have e₁ : digit u 1 = digit v 1 := by omega
  have e₀ : digit u 0 = digit v 0 := by omega
  calc u = _ := digits u hu
       _ = v := by rw [e₀, e₁, e₂, e₃, ← digits v hv]

-- Split the base-29 mask by its last digit. Store each slab as packed 128-bit limbs.
private def joinLimbs : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ||| (joinLimbs xs <<< 128)

private def rowData : Array (List ℕ) := #[
  [0x14000000000000010000000000000028, 0x4000000080000000000000,
    0xa0000000000000080000000000a0000],
  [0x14000000000000010000000000000008, 0x4000000080000000000000,
    0xa0000000000000080000400000a0000],
  [0x14000000000000008000000000000028, 0x80000000000000080000000000000,
    0xa000000000000008000400000080000],
  [0x2000000040000008000000080, 0x10008000000000050000000, 0x200000000000000a0000000000000040],
  [0x400000000000000a0000000000000080, 0x220100000000000500000000000000,
    0x20000000200000040000000800000000],
  [0x2000000040000000000000080, 0x10008000000000050000000, 0xa00000000000000a0000000000000040],
  [0x2000000040000008000000080, 0x10008000000000050000000, 0xa00000000000000a0000000000000040],
  [0x400000000000000a0000000000000080, 0x10008000200000040000000,
    0xa00000000000000a0000000000000040],
  [0x400000000000000a0000000000000080, 0x200100000000000500000000000000,
    0xa0000000200000040000000800000000],
  [0x200000000000000500, 0x400000000001000800000000005, 0x100000002000000400, 0x2],
  [0x200000000000000a00, 0x20001000000000040005, 0x500000000000000500, 0x2],
  [0x200000000000000500, 0x400000000001000800000000005, 0x500000002000000400, 0x2],
  [0x500000000000800400000000001000, 0x5000000000000002000000000000,
    0x20000000000000050000000000, 0x10],
  [0x50000800000000020002000, 0x280000000000000100000, 0x1000000000000005000, 0x28],
  [0x200000040000800400000000001000, 0x280000000000000100000, 0x1000000000000005000, 0x28],
  [0x200000040000800400000000005000, 0x280000000000000100000, 0x1000000000000005000, 0x28],
  [0x500000000000800400000000001000, 0x5000000000000002000000000000, 0x1000000010000002000,
    0x28],
  [0x50000800000000020002000, 0x280000000000000100000, 0x80000000000001000000000000001000,
    0x28],
  [0x200000040000800400000000001000, 0x280000000000000100000,
    0x80000000000001000000000000001000, 0x28],
  [0x1000000000000005000000000004002, 0x10000000000000028000000000000, 0x14000000000000008000,
    0x40],
  [0x1000000000000005000000000004002, 0x800000008000001000000, 0x14000000000000008000, 0x80],
  [0x100000000000000280000000, 0x800000000000001400000, 0x14000000000000010000, 0x800080],
  [0x100000000000000280004000, 0x800000000000001400000, 0x14000000000000010000, 0x800080],
  [0x100000000000000280000000, 0x800000000000001400000, 0x14400000000000010000, 0x800080],
  [0x14000000000000008000000100000000, 0x80000000000000040000000000000,
    0x400000000000001400000000000, 0x1400000],
  [0x14000000000000008000000100000020, 0x80000000000000040000000000000,
    0x400000000000001400000000000, 0x1400000],
  [0x10000000100000000000000280000000, 0x80000000000000040000000800000,
    0x400000000000001400000000000, 0x1400000],
  [0x14000000000000008000000100000000, 0x80000000000000040000000000000,
    0x400000000000001440000000000, 0x1400000],
  [0x100000000000000280000000, 0x800000000000001400000, 0x400000004000000800000010000,
    0x1400000],
  [0x1400000000000000800000000, 0x10000a000000000000004000000, 0xa00000000000000400044000,
    0x2000000],
  [0x400000000000000a0000000000000040, 0x200100000000000500000000000000,
    0xa00000000000000800004000, 0x4000000],
  [0x400000000000000a0000000000000040, 0x200100000000000500000000000000,
    0x80000000a00000000000000800000000, 0x4000000],
  [0xa00000000000000800000008, 0xa000000000000004000000, 0x140000000000000080000000000a0000,
    0x8000000],
  [0x1400000000000000800000000, 0x10000a000000000000004000000, 0xa00000000000000400040000,
    0xa000000],
  [0x1400000000000000800000000, 0x200100002000000400000004000000, 0xa00000000000000400000000,
    0x14000000],
  [0x400000000000000a000000000, 0x400000000001000800010000002, 0x2000000000000005000000000,
    0x20000000],
  [0x400000000000000a000000000, 0x400000000001000800010000002, 0xa000000000000005000000000,
    0x20000000],
  [0x200000000000000a000000000, 0x20010000000000050000000, 0xa000000020000004000000040,
    0x20000000],
  [0x80000000000000200000002000000400, 0x400000000001000800000000002,
    0xa000000000000005000000000, 0x40000000],
  [0x500000000000800400000000001000, 0x5000000000000002000000000000,
    0x20000000000000050000000000, 0x80000010],
  [0x1000000000000005000000000004002, 0x10000000000000028000000000000,
    0x8000014000000000000008000, 0x80000040],
  [0x500000000000800400000000001000, 0x5000000000000002000000000000,
    0x20000000000000010000000000, 0x88000010],
  [0x28000000000000010000000200, 0x200000000000000a0000, 0xa00000000000000500, 0x200000002],
  [0x28000000000000020000000020, 0x200000000000000a0000, 0x10000000200000000000000500,
    0x280000000],
  [0x28000000000000020000000000, 0x200000000000000a0000, 0x10000000200000040000000500,
    0x280000000],
  [0x400028000000000000020000000000, 0x2800000000000002000000020000,
    0x20000000000000050000000000, 0x280000000],
  [0x50000000000080040000000, 0x28000000080000010000000200000, 0x140000000000000100000000000,
    0x800000000],
  [0x50000000000040020000000, 0x20000000280000000000000200000, 0x140000000000000100000001000,
    0x800000000],
  [0x1000000000000002800080000000002, 0x28000000000000028000000000000,
    0x280000000000000100000000000, 0x800000000],
  [0x50000000000080040000000, 0x8000000080000010000000200000,
    0x80000140000000000000100000000000, 0x800000000]]

private def slabRows : Array (List ℕ) := #[
  [35, 33, 36, 39, 19, 0, 6, 44, 46, 25, 8, 10, 13, 21, 33],
  [40, 12, 19, 0, 6, 44, 46, 25, 8, 10, 13, 28, 34, 38, 12],
  [3, 0, 6, 44, 46, 25, 8, 10, 13, 28, 34, 38, 12, 19, 0],
  [49, 44, 46, 25, 8, 10, 13, 28, 34, 38, 12, 19, 0, 6, 44],
  [4, 25, 8, 10, 13, 28, 34, 38, 12, 19, 0, 6, 44, 46, 25],
  [17, 10, 13, 28, 34, 38, 12, 19, 0, 6, 44, 46, 25, 8, 10],
  [30, 28, 34, 38, 16, 20, 32, 37, 45, 48, 2, 7, 42, 47, 26],
  [18, 11, 14, 22, 33, 36, 39, 19, 0, 5, 42, 47, 26, 31, 11],
  [29, 22, 33, 36, 39, 19, 0, 5, 42, 47, 26, 31, 11, 14, 22],
  [41, 36, 39, 19, 0, 5, 42, 47, 26, 31, 11, 14, 22, 33, 36],
  [1, 19, 0, 5, 42, 47, 26, 31, 11, 14, 22, 33, 36, 39, 19],
  [43, 5, 42, 47, 26, 31, 11, 14, 22, 33, 36, 39, 19, 0, 6],
  [27, 46, 24, 31, 11, 14, 22, 33, 36, 39, 19, 0, 6, 44, 46],
  [9, 31, 11, 14, 22, 33, 36, 39, 19, 0, 6, 44, 46, 24, 31],
  [23, 15, 21, 33, 36, 39, 19, 0, 6, 44, 46, 25, 8, 10, 13]]

private def mask (z : ℕ) :=
  (slabRows[z]!).foldr (fun r m ↦ joinLimbs (rowData[r]!) ||| (m <<< 841)) 0
private def clearShifts (z t : ℕ) : Bool := gaps.all fun k ↦
  (z == t && k == 0) || (mask z &&& (mask t >>> k) == 0 && mask t &&& (mask z >>> k) == 0)

private theorem mask_clear : ∀ z t : Fin 15,
    (z.val : ZMod 15) - t.val ∈ ({-1, 0, 1} : Finset (ZMod 15)) →
    clearShifts z.val t.val = true := by decide +kernel

-- Evaluate finite checks in short blocks to avoid building a deep chain of `Fin.succ`
-- terms in the kernel. Out-of-range entries of the final block are ignored.
private def checkBlocks {m : ℕ} (p : Fin m → Bool) : Bool :=
  (List.range (m / 32 + 1)).all fun row ↦ (List.range 32).all fun col ↦
    if h : 32 * row + col < m then p ⟨32 * row + col, h⟩ else true

private theorem checkAll {m : ℕ} (p : Fin m → Bool) (h : checkBlocks p = true) (i : Fin m) :
    p i = true := by
  have hr : i.val / 32 ∈ List.range (m / 32 + 1) := List.mem_range.mpr (by omega)
  have hc : i.val % 32 ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h _ hr) _ hc
  simpa only [Nat.div_add_mod, dite_eq_left i.isLt] using ok

private theorem all_live : ∀ i : Fin 2842, (mask (digit (raw i) 3)).testBit (padded (raw i)) := by
  apply checkAll; decide +kernel

-- In this ordering the last three words are the parents. The nine-word suffix before
-- translation corresponds to auxiliary words confusable with a pair endpoint.
private def groupKey (u : ℕ) : ℕ :=
  let group := if u = 3594 ∨ u = 40300 ∨ u = 47489 then 2 else
    if u ∈ ([894, 914, 7644, 37584, 37601, 44789] : List ℕ) then 1 else 0
  group * 50625 + u

private theorem key_check : checkBlocks (fun j : Fin 2841 ↦
    decide (groupKey (raw j.castSucc) < groupKey (raw j.succ))) = true := by decide +kernel

private theorem raw_strict : StrictMono (fun i ↦ groupKey (raw i)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact of_decide_eq_true (checkAll _ key_check i)

private theorem raw_bound (i) : raw i < 50625 := of_decide_eq_true
  (checkAll (fun j ↦ decide (raw j < 50625)) (by decide +kernel) i)

private theorem base_sep {i j : Fin 2842} (h : CycleWordsClose (word (raw i)) (word (raw j))) :
    i = j := by
  let u := raw i; let v := raw j
  have live (k : Fin 2842) := all_live k
  let z : Fin 15 := ⟨digit u 3, Nat.mod_lt _ (by decide)⟩
  let t : Fin 15 := ⟨digit v 3, Nat.mod_lt _ (by decide)⟩
  let k := ((padded u : ℤ) - padded v).natAbs
  have clear := List.all_eq_true.mp (mask_clear z t (h 3)) k (gap_mem h)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at clear
  rcases clear with ⟨top, zero⟩ | ⟨lr, rl⟩
  · apply raw_strict.injective; apply congrArg groupKey
    apply padded_inj (raw_bound i) (raw_bound j) top
    change padded u = padded v
    dsimp [k] at zero; omega
  · by_cases le : padded u ≤ padded v
    · have gap : k = padded v - padded u := by dsimp [k]; omega
      rw [gap] at lr; exact (no_overlap (live i) (live j) le lr).elim
    · have rev : padded v ≤ padded u := by omega
      have gap : k = padded u - padded v := by dsimp [k]; omega
      rw [gap] at rl; exact (no_overlap (live j) (live i) rev rl).elim

private abbrev W := Fin 4 → ZMod 15
private def ep (c : Bool) (j : Fin 3) : ℕ :=
  if c then #[3594, 40300, 47489][j.val]! else #[3819, 37150, 47714][j.val]!
private def coreIx (i : Fin 2839) : Fin 2842 := ⟨i.val, by omega⟩
private def core (i : Fin 2839) : W := word (raw (coreIx i))
private def endpoint (c : Bool) (p : Fin 3) : W := word (ep c p)
private def shift (i : Fin 4) : ZMod 15 := if i.val = 2 then -1 else 0
private def index : Fin 2833 ⊕ Fin 9 ≃ Fin 2842 := finSumFinEquiv
private def aux (j : Fin 2833 ⊕ Fin 9) : W := word (raw (index j)) + shift
private def label (i : Fin 9) : Bool := decide (6 ≤ i.val)

-- At each port `true` is the parent. Six auxiliary words meet false endpoints and three
-- meet true endpoints; the first 2833 translated words meet neither.
private def touching (a : W) (c : Bool) : Bool :=
  (List.finRange 3).any fun p ↦ (List.finRange 4).all fun j ↦
    decide ((a j - endpoint c p j) ∈ ({-1, 0, 1} : Finset (ZMod 15)))

private theorem touches_of_close {a : W} {p : Fin 3} {c : Bool}
    (h : CycleWordsClose a (endpoint c p)) : touching a c = true :=
  List.any_eq_true.mpr ⟨p, List.mem_finRange _,
    List.all_eq_true.mpr (fun j _ ↦ decide_eq_true (h j))⟩

private theorem core_far : ∀ i : Fin 2839,
    (!touching (core i) false && !touching (core i) true) = true := by
  apply checkAll; decide +kernel

private theorem neutral_far : ∀ i : Fin 2833,
    (!touching (aux (.inl i)) false && !touching (aux (.inl i)) true) = true := by
  apply checkAll; decide +kernel

private theorem port_sep : ∀ c (i j : Fin 3), (∀ k : Fin 4,
    endpoint c i k - endpoint c j k ∈ ({-1, 0, 1} : Finset (ZMod 15))) → i = j := by decide +kernel

private theorem labels_checked : ∀ i : Fin 9, ∀ c,
    touching (aux (.inr i)) c = true → label i = c := by
  decide +kernel

private theorem no_touch (a : W) (ok : (!touching a false && !touching a true) = true)
    (c : Bool) (p : Fin 3) : ¬ CycleWordsClose a (endpoint c p) := by
  intro h; have yes := touches_of_close h
  cases c <;> simp [yes] at ok

end Fifteen

open Fifteen in
/-- **Independent codes from every squaring of the fifteen-cycle profile.**
For each $k\ge0$, the $k$-fold square of $(2842,3,2842,2833)$ supplies an independent code in
length $4\cdot2^k$ over $\mathbb Z/15\mathbb Z$ with exactly the resulting code coordinate.

Source: Buys, Polak and Zuiddam,
[arXiv:2607.29681v1, §2, Theorem 1 and §3, pp. 1–3](https://arxiv.org/pdf/2607.29681v1#page=3), for
profile multiplication (attributed there to Gao), the fifteen-cycle starting profile and its ten
squarings. The statement for every number of squarings is not stated there and is proved here. -/
theorem fifteenCycleCode_of_squaring (k : ℕ) :
    ∃ C : Finset (Fin (2 ^ k * 4) → ZMod 15), IsCycleCode 15 C ∧
      C.card = (bpzProfileSquareIter k bpzC15Pi1).code.toNat := by
  apply exists_cycleCode_of_profile_squaring bpzC15Pi1 core endpoint (fun _ ↦ true) aux label
    (k := k)
  · intro i j h; exact Fin.ext (congrArg (Fin.val (n := 2842)) (base_sep h))
  · intro i; exact no_touch _ (core_far i)
  · intro c i j; exact port_sep c i j
  · intro i j; exact port_sep true i j
  · intro i j h; apply index.injective; apply base_sep; intro x
    have hx := h x
    change word (raw (index i)) x + shift x - (word (raw (index j)) x + shift x) ∈ _ at hx
    rwa [add_sub_add_right_eq_sub] at hx
  · intro i; exact no_touch _ (neutral_far i)
  · intro i c p h; exact labels_checked i c (touches_of_close h)
  all_goals simp only [Fintype.card_fin]; rfl

/-- **Buys–Polak–Zuiddam code for the fifteen-cycle in dimension 4096.** Let $c$ be the code
coordinate of the $1024$-block fifteen-cycle profile $\pi_{1024}$ of Buys–Polak–Zuiddam. There is
a finite set of words of length $4096$ over $\mathbb{Z}/15\mathbb{Z}$ that is an independent code
for the $15$-cycle and has exactly $\max(c, 0)$ elements.

Source: Buys, Polak and Zuiddam,
[arXiv:2607.29681v1, §3, "The cycle $C_{15}$", p. 3](https://arxiv.org/pdf/2607.29681v1#page=3). -/
theorem bpz2026CycleFifteenConstruction :
  ∃ A : Finset (Fin 4096 → ZMod 15), IsCycleCode 15 A ∧ A.card = bpzC15Pi1024.code.toNat :=
  fifteenCycleCode_of_squaring 10

/-- **Buys–Polak–Zuiddam lower bound for the capacity of the fifteen-cycle.** Let $c$ be the
code coordinate of the $1024$-block fifteen-cycle profile $\pi_{1024}$ of Buys–Polak–Zuiddam.
Then $\max(c, 0)^{1/4096}$ is at most the Shannon capacity of the $15$-cycle, as an inequality
in $[0, \infty]$.

Source: Buys, Polak and Zuiddam,
[arXiv:2607.29681v1, §3, "The cycle $C_{15}$", p. 3](https://arxiv.org/pdf/2607.29681v1#page=3). -/
theorem bpz2026CycleFifteenLowerBound :
  ENNReal.rpow (bpzC15Pi1024.code.toNat : ENNReal) ((4096 : ℝ)⁻¹) ≤ shannonCapacityCycle 15 :=
  cycleConstruction_implies_lowerBound 15 4096 _ (by decide) bpz2026CycleFifteenConstruction

end MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted
