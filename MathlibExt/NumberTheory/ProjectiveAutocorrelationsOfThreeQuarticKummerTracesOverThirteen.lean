/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Projective correlations of three quadratic-character traces
-/
namespace QuarticKummerCorrelation
open Finset
private abbrev K :=
  ZMod 13

private abbrev G :=
  Fin 2184

private abbrev V :=
  Fin 14

private instance instThirteenKummerPrime : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

private def lam : Fin 3 → ℕ :=
  ![2, 3, 4]

private def a (g : G) : ℕ :=
  if g.val < 2028 then 1 else 0

private def b (g : G) : ℕ :=
  if g.val < 2028 then g.val / 156 else 1

private def c (g : G) : ℕ :=
  if g.val < 2028 then g.val / 12 % 13 else (g.val - 2028) / 13 + 1

private def d (g : G) : ℕ :=
  if g.val < 2028 then (b g * c g + 1 + g.val % 12) % 13 else (g.val - 2028) % 13

private def mat (g : G) : K × K × K × K :=
  (a g, b g, c g, d g)

private def back (w : K × K × K × K) : G :=
  let (u, v, x, y) := w
  ⟨(if u = 1 then v.val * 156 + x.val * 12 + ((y - v * x).val - 1)
      else 2028 + (x.val - 1) * 13 + y.val) %
      2184,
    by omega⟩

private def normal (w : K × K × K × K) : Prop :=
  let (u, v, x, y) := w
  (u = 1 ∨ (u = 0 ∧ v = 1)) ∧ u * y - v * x ≠ 0

private instance instNormalizedKummerMatrix (w : K × K × K × K) : Decidable (normal w) :=
  by unfold normal; infer_instance

private lemma reps :
    (∀ g : G, normal (mat g) ∧ back (mat g) = g) ∧
      ∀ u v x y : K, normal (u, v, x, y) → mat (back (u, v, x, y)) = (u, v, x, y) :=
  by refine ⟨?_, ?_⟩ <;> decide +kernel

private def inv (i : ℕ) : ℕ :=
  ![0, 1, 7, 9, 10, 8, 11, 2, 5, 3, 4, 6, 12] (⟨i % 13, by omega⟩ : Fin 13)

private def ux (g : G) (x : V) : ℕ :=
  if x.val = 13 then a g else (a g * x.val + b g) % 13

private def vz (g : G) (x : V) : ℕ :=
  if x.val = 13 then c g else (c g * x.val + d g) % 13

private def im (g : G) (x : V) : V :=
  let z := vz g x
  if z = 0 then 13 else ⟨(ux g x * inv z) % 13, by omega⟩

private def chi (x : ℕ) : ℤ :=
  let h := x % 13
  if h = 0 then 0 else if h = 1 ∨ h = 3 ∨ h = 4 ∨ h = 9 ∨ h = 10 ∨ h = 12 then 1 else -1

private def trc (l : Fin 3) (x : V) : ℤ :=
  if x.val = 13 then 0 else chi (x.val * (x.val + 12) * (x.val + 13 - lam l))

private def pt (x : V) : K × K :=
  if x.val = 13 then (1, 0) else (x.val, 1)

private def quart (l : Fin 3) (p : K × K) : K :=
  p.1 * p.2 * (p.1 - p.2) * (p.1 - (lam l : K) * p.2)

private lemma scale (l : Fin 3) (x z t : K) :
    quart l (t * x, t * z) = t ^ 4 * quart l (x, z) := by unfold quart; ring

private lemma traceOK :
    (∀ k : K, chi k.val = if k = 0 then 0 else if ∃ u : K, u ^ 2 = k then 1 else -1) ∧
      (∀ l x, trc l x = chi (quart l (pt x)).val) ∧
        (∀ u v : K, u ≠ 0 → chi (u ^ 4 * v).val = chi v.val) :=
  by decide +kernel

private lemma invOK : ∀ n : Fin 13, n ≠ 0 → (inv n.val * n.val) % 13 = 1 := by
  decide +kernel

private def correl (l : Fin 3) (g : G) : ℤ :=
  ∑ x : V, trc l x * trc l (im g x)

private def preserves (l : Fin 3) (g : G) : Bool :=
  decide (∀ x : V, trc l (im g x) = 0 ↔ trc l x = 0)

private def packed0x0 : Fin 7 → ℕ :=
  ![0x271c3e4e949f293a4e749d293e52749f8, 0x2347c632952d47be117c5cf751ef9c231,
    0x26f8c1cf8be3293df0742918cdce7d1d0, 0x1f394a317c5f4a420f7c214a3e2f8c652,
    0x29183a8f73a718d20e83df2945f17ba11, 0x2338c6137be8e7ba2f8c1efa5a929462f,
    0x1f07ba117ce528c5f18be3194a6f8c1cf]

private def packed0x1 : Fin 7 → ℕ :=
  ![0x1f163e317c63084290a42749459183d90, 0x19483a2ea458f8c26f7c5ef8427083e33,
    0x28c8ba948b2917be4e749ef8d191a51d1, 0x22f9c5f084e107be2f7ce117b234745d0,
    0x20f831f08b232a4e14852108462f8c5ec, 0x23073dd47be708c6718ce3184defa39ee,
    0x22ca4270a3df0a463183d9193a9264610]

private def packed0x2 : Fin 7 → ℕ :=
  ![0x22c8ca9383e747c1d18bd918c1ef845f1, 0x19183d907c24e7be918d1ef74a0f831f0,
    0x1918be307be118b1f18ba0fa4df09d251, 0x2118422c951d28b1f08c63483df484e14,
    0x1f08d20e83df2945f18be3293df074291, 0x2707d2318421484df28462c7c62e83e93,
    0x26f7c5ef645cc8d1f48428e7c6318322c]

private def packed0x3 : Fin 7 → ℕ :=
  ![0x1f3845ec8d1f09c9d18ba5383e9163e30, 0x213645908c62f75210a3e9163a2c7be2f,
    0x20f9d1f07462f6463093e70a42108c68f, 0x20f8ca54b51ef845f18be307be96a4a51,
    0x21493e1285231a4612a5a70a3df0a4631, 0x2118be318c24f9c290842318bdf48c1f3,
    0x23084290a4272942318c61294e1485210]

private def packed0x4 : Fin 7 → ℕ :=
  ![0x2909be11a3df18c610852137ca118c5f1, 0x1f08c63483df484ed4942348c690941f2,
    0x2118be9183a8f73a718cdce7d1d08d1f1, 0x190931f2a426f8468f7c6146462f8c1ef,
    0x2337c58f7c6318322c9c1f4a3a109522e, 0x2717c213841f17ca318c64f8be109c20f,
    0x20c74692841d4a3e13645908c62f7b22f]

private def packed0x5 : Fin 7 → ℕ :=
  ![0x2307be117c62ca422f7d2307ce1493d92, 0x2908cdce7d1d08d1f18be9183a8f73a71,
    0x2107522f7d2307ce1493e307be117c62c, 0x1f084e10a3e13645908c62f64a0c74692,
    0x20f8cdf163df17ca318c64f8bdec8be71, 0x2109522e6424c7c6318322c9c1f484270,
    0x2146462f8c1ef845f2a426f8468f7c68e]

private def packed0x6 : Fin 7 → ℕ :=
  ![0x2138be307be96a4a518ca54b51ef845f1, 0x28f7c6d4942348c690941f08c63483df4,
    0x210a42908c610852137ca117ca909be11, 0x2108462f8c672942318c61294e317c630,
    0x1f48c1f38524f8c24f9c2908423185214, 0x270a3df0a463183e1285231a4612a5a2f,
    0x1918be3293df0742918d20e83df2945f1]

private def packed0x7 : Fin 7 → ℕ :=
  ![0x2318be3093e70a42108c60f9d1f07462f, 0x2117b23475210a3e9163a2ca3e1364590,
    0x2309bdf17bdf09c9d18ba5383def8bdf3, 0x2318322c9c1f4645cc8d1f48428ea458f,
    0x22c7c62e83e937c2318421484df2845f1, 0x22c8ce3184defa39ee73dd47be708c671,
    0x1ef845f08c63483df484e118422c951d2]

private def packed0x8 : Fin 7 → ℕ :=
  ![0x20f641f08b1f18ba0fa4df0851918be30, 0x1f08b232a4e4e7be918d1ef74a7494591,
    0x1ef845f18b29083e747c1d18bd9183e0c, 0x19193a92646108c270a3df0a463183e30,
    0x2938be3194a6f8c1cf7ba117ce528c5f1, 0x21384214852108462f8c60f831f08b232,
    0x22ea522c7be2f7ce117b2347b22f9c5f0]

private def packed0x9 : Fin 7 → ℕ :=
  ![0x1d16520e8ba917be4e749ef8d1d17428c, 0x27083e337c58fa458f8c26f7c5ef64694,
    0x2749459183d907c2317c63084290a4210, 0x1ee749d293e52749f8c3e4e949f293a4e,
    0x1ce9c62f8c1efa5a92946338c6137be8e, 0x2528c5f18d20e83df2945f18be9183a8f,
    0x2529be3073df4a420f7c214a3dee845f3]

private def packed0x10 : Fin 7 → ℕ :=
  ![0x1ce7d1d08d1f18be3293df0742918be31, 0x1cf751ef9c2319c632952d47be117c633,
    0x1d27d29083df08528f7d29083df08528f, 0x24f8be72942318c61294e4e7be918d1ef,
    0x1d27be347c2727462e94e0f7c5f28c631, 0x24e749ef8d1ce759d8c3ace73a917be4e,
    0x1f28c63193e2f7c2727462e94e0fa45ef]

private def packed0x11 : Fin 7 → ℕ :=
  ![0x24e7be918d1ef74a72942318c61294df1, 0x29474a308ba308c9cf94defa3a8f7ce4f,
    0x20f841f0949f67ca4fa51f27cdee7cdf2, 0x2318c5ef8c631761d18d210a462e93a4e,
    0x1d274634842918ba4e8c6317be318c5d8, 0x26f73e6f93e947c9efb3e5283e107c252,
    0x26f7d1d47be727be51845d18464ea51d2]

private def packed1x0 : Fin 7 → ℕ :=
  ![0x1ed7bdf47b28c6318c739cb929d272d58, 0x1d19322a645f272a0d7b4d49354f7ae31,
    0x1ef4b9ed7412a63df3945728be4c7ad6e, 0x1ef53dae6492f8c5d27b1ad9362e8b9ec,
    0x14c5bdef951ed7c2106320f7b1ec8adb1, 0x22f7366f53d509322a6b9f283e2a6356f,
    0x1ed839ee745917b1af8be4c7ad6e7464c]

private def packed1x1 : Fin 7 → ℕ :=
  ![0x194645ac6c6096ce1063dea64191a360c, 0x14c8322f8422f931af7b20c641f164a0a,
    0x1896be307bded631f19c22c835b4641af, 0x20d7c22c7a98c5b60f951ae6492f8ae6c,
    0x1907b16fa4190939b14462c5bd6f7d24f, 0x20b7bd4f7362d7c9ac8adb17bd4f6b992,
    0x2307bded83d8e62e8d641918b9d16318f]

private def packed1x2 : Fin 7 → ℕ :=
  ![0x23063dee6b5908bded636108ae6c625af, 0x18c42a31351346b5f47c54c82e0f631ac,
    0x1af83dec642307b5cf62a317be0b93234, 0x1936a2917c58b7b20c7b18f942297b12d,
    0x1eb7b98f6c9917bdaf8bdcd9bd4f5424c, 0x1909398f6b22d8522c6320c7c5b28260d,
    0x16f83e307ba33a31ac635ef641ec5be90]

private def packed1x3 : Fin 7 → ℕ :=
  ![0x2917c58b7b22d7c1906ae915c1b16416c, 0x1f283e0963590629ef6c231649cf64da8,
    0x230a314c732516460c63da97ca0c845cf, 0x22c7c5f05457163dac8a9917c9ca835ed,
    0x21063e326310c82a2e845ec8b26c5bd8f, 0x2304c15183df083e485adef6b1b1825b3,
    0x18e62e8d6418f72630641ef8b5ec7ad74]

private def packed1x4 : Fin 7 → ℕ :=
  ![0x20fa2dec63d8c645746ad317b24f7b60f, 0x18f6b22d8522c6318c7b150a35917bdb0,
    0x193a457082a2e5cdaa4be31749ec6b64d, 0x22c8358f72630641ef8b60c7be2f63daa,
    0x20f7bdab5be0f8320c841f17b58c7c670, 0x1f47c54c82e2c94990441ce6522f6498c,
    0x18c8b1ec841f4939ef6b25163dac4d1ad]

private def packed1x5 : Fin 7 → ℕ :=
  ![0x22d7c1906ae915c1ef9318c63e0e8b58c, 0x28d7c5ee6bdcd7bdab8a9ae7ca0f8a98d,
    0x16f7d18c7b150a35917bdef8b1a95c1af, 0x1916c50d8322d8460c7b58c6c5118b16f,
    0x18f942297b1ef9318c63e0e8b58d7be6f, 0x22c8b56b8b1eb7d1506c58953dd3831ec,
    0x20c63da97ca0c844cc651d08399463e11]

private def packed1x6 : Fin 7 → ℕ :=
  ![0x114845ef8a60e5398f3524d53deb8c5ed, 0x20c7b5ec8b26c5bd8f8b22c5321074a29,
    0x20d7b1ec6458c63d708d1cd7a9906468d, 0x1d16318f82e0c7be2f63daa64daf6d1ac,
    0x10c7c18f7c5b17b1ee6b6515bd8f6462e, 0x20c7c5b28260d7adef8b1a95c1afa360d,
    0x1ec7258b8c1ac93e4f8ba2e7b1ef4b9ed]

private def packed1x7 : Fin 7 → ℕ :=
  ![0x20c8bdec7ad748c130545af6d1ac835ec, 0x1908d1896b28c7ba2f635906d1906bd4c,
    0x1ac8c18f7ba2f6498c83def6ad4a8b28e, 0x230635b08a1ef9c54b6c5e67b23283d8c,
    0x1b16416c5be0f8c18d7be6f645b14358f, 0x1b15c66f4b9b4629925bd4c5bdef951ed,
    0x1ea631b083e8b7b18f6320d431f063df1]

private def packed1x8 : Fin 7 → ℕ :=
  ![0x1b08a1ef8b17163d916ce2993e0d7c22c, 0x20f7b1908c18c6322c7b2107d18f8c18d,
    0x151632105460b7b28a645d17adae4b5af, 0x1cf7ca0f8258d642118b22d5ae2c7ae8c,
    0x18f519ea9494a93f127bdf47b28c6318c, 0x1ec6bdf17c1515c58f6b2117be298394e,
    0x1ac93e4f5464f636307ad92839ee74591]

private def packed1x9 : Fin 7 → ℕ :=
  ![0x1cd8b5f26b2915c20a8b9736a9c962e30, 0x26f4b9b46299272dca939cb93e4f7bd4f,
    0x1ee63db2645ef6bdf17b9af735ef6ad71, 0x1cd5464f636307ad927412a63df394572,
    0x1ec8320f7c20f9216b7bd916318f5c234, 0x22f63590a312e551927520c8422f931af,
    0x22f7b58d8416f83e0c832107c5aca31ee]

private def packed1x10 : Fin 7 → ℕ :=
  ![0x17163d916ce297c5ee635af92a2f6b590, 0x1ee8ce8c6b18d7be0c8b611831ed6322c,
    0x18f72dca939cb93e4f7c2106320f7b1ec, 0x1924bd915d1ab4c5ec93dec7b9ad9456f,
    0x1e67b2327c5ee635af92a2f5b60f951ae, 0x18a8c5ef82e4e7bdac9458f6b27152db1,
    0x28a645d17adae539efc394e9494a7b5cf]

private def packed1x11 : Fin 7 → ℕ :=
  ![0x18a7bdb08c59273df4541b16254f74dec, 0x1507c14f7bd6e7d1d05518e6ba316c58b,
    0x2315be298ba3133dcd732118b94c8b68b, 0x1ef7bdec7cdca5b25263dec93d727bd8a,
    0x1ea7c16f741eaa3dd37ad8f73d8f7a9f2, 0x15193dad4c9d08b1cc6b5926b64c6b598,
    0x1cd541b18a64c93dcf93d8f931eb93d8a]

private def packed2x0 : Fin 7 → ℕ :=
  ![0x1ed5b9789294e73a4e7496e53a4a5b9d8, 0x22d7b932735ea7ca2d739ca8ba4f9392d,
    0x1cf73a4d8bdce7394e8b5ed8c96e7bd4f, 0x14a94a2d935ce8b5ee73e2e5362f4b552,
    0x1ce749d25e14e8be2d7c9ea5b9ee8aa2d, 0x22e8b5cf7a9cd7396f8ba4f7be2e5356a,
    0x21172a2e93e4e4b5ed4c9cd7a9f28b5ce]

private def packed2x1 : Fin 7 → ℕ :=
  ![0x1b48318e8b90e832914462ea45c86218e, 0x1108c58e6c1ad7c1ee646096be2d63d4f,
    0x2107bdcc7b1b06260f741ad7c688645ce, 0x12d549cf73a4d6b1b47be0a8b1ed741cc,
    0x18f6c61083da97362f6b1ec7c1ad5522f, 0x1114c9cd7a9f28b5ce8bd2d549cf73a4d,
    0x22c7b688645ce442316398e8b90e83291]

private def packed2x2 : Fin 7 → ℕ :=
  ![0x18863a1163db18420f6a5cd6b1b47be0a, 0x2107bdcc7b1b06b5f07b9918262ea45c8,
    0x22e93e4e4b5ed8bdac7b1f06b554741cc, 0x1b06260f741ad7c5af8b58f53db4831ca,
    0x20c8c96e7bd4f8b5ee8be2d7c9ea5b9ee, 0x231a39ac6d1ef82a2c7b5af8b58f53db4,
    0x1f06b55464a3143df06b1ed64a2c6320a]

private def packed2x3 : Fin 7 → ℕ :=
  ![0x1ef7bd917c62f6b64883d917b22f6b1ec, 0x22e93def8b94d8b19164a908b94c63d91,
    0x1a8631f27be2d8462c8ba4c5518c8456f, 0x2098bdce7394e8b5ed8ba2d73dea735ce,
    0x1ac7b58f6c61083da9735b06b5f07b991, 0x1d06b5f17312c82a48a520e64a3143df0,
    0x1ef631b16452aa3990441cc951b06260f]

private def packed2x4 : Fin 7 → ℕ :=
  ![0x22d7b9cf8b94d6a18c7c9ef8b6116bdb1, 0x2907514c8492e4322f6b64883d917b1ce,
    0x18e8bd2d549cf73a4d72a2e93e4e4b5ed, 0x1ad5522ea45c86218e84688645ce44231,
    0x20ca45116c18983dd06b5f18bdac7b1f0, 0x2107bdcc7b18f6c61083da97358e8b90e,
    0x1cd7a9f28b5ce6be2d63d4f6d20c741cc]

private def packed2x5 : Fin 7 → ℕ :=
  ![0x1b06b5f07b991825ac6d1ef82a2c7b532, 0x1f173a2d7b9cf8b94d8bdce7394e8b5ed,
    0x1917b1b06b5f07b991825b06260f741ad, 0x20f6a5cd4aa8e64110732548bdad9220f,
    0x1ef631b1646907514c8492e4318f6c610, 0x22d73dea735ce64a3143df06b1ed6bdb1,
    0x1cc4b20a92294839a8631f27be2d8462e]

private def packed2x6 : Fin 7 → ℕ :=
  ![0x1ec8aa2d52a528b64d8aa2d52a528b64d, 0x1917c5d0732107bdcc7b1d0732107bdcc,
    0x1ef731ec6bdb17bd8c6c59163d917bdef, 0x2944228b42daf6c5ef631b1645d073210,
    0x22d52a528b64d63d917bdef645f1a528b, 0x1af6c5ef631b16458f645ef7bd917c62a,
    0x1ed8be2d7c9ea5b9ee5be2e93def8b94d]

private def packed2x7 : Fin 7 → ℕ :=
  ![0x22e5322f6b1ec7c1ad551ac6d1ef82a2c, 0x14f6d20c6a18c7c9ef8b6118b19164a90,
    0x1ef7bd917c5928c50f7c1ac7b5af8b58f, 0x16e7bd4f8b5ee8b22e931546321163d91,
    0x22f6b64883d917b1928b18c82a31a3a32, 0x24d5a9ce749d25e14e5b9789294e73a4e,
    0x22e535ca8ba4f9392d7b62f4b55273dce]

private def packed2x8 : Fin 7 → ℕ :=
  ![0x1f28b5ce73a2d7b9cf8b94d5be2e93def, 0x14a94a2d9362e8b5cf7a9cd73932735ea,
    0x16e53a4a5b9d88c96e7bd4f8b5ee8aa2d, 0x22f739ce53a2d7b62f8b5f27a96e7b9d2,
    0x1545be2e93def8b94d8c96e7bd4f8b5ee, 0x18c845af8b58f53db48322f6b1ec7c1ad,
    0x20a8b1ed8bdad9220f645ec8b22e93154]

private def packed2x9 : Fin 7 → ℕ :=
  ![0x1ef7bd917c5a8631f27be2d845ac6d1ef, 0x22d7c9ea5b9ee64a2c6320a8c68e63d91,
    0x1928c50f7c1ac7b62c64592a422e5322f, 0x1cd8ba2d73dea735ce73a2d7b9cf8b94d,
    0x22d845b06260f741ad7c58f6c61083da9, 0x1ee64609a41d4532124b90c6a18c7c9ef,
    0x1ef631b1645cc4b20a92294839b06b5f0]

private def packed2x10 : Fin 7 → ℕ :=
  ![0x1ce7394e8b5ed8bdad9220f645ec6bdb1, 0x12aa3990441cc951928c50f7c1ac7b62f,
    0x1ce7496e53a4a5b9d85a9ce749d25e14e, 0x16e7ba2f4b55273dce93532735ea7ca2d,
    0x24e4b5ed8ba2d73dea735ce8be2d7c9ea, 0x14a94a2d9362f739ce53a2d7b5ca8ba4f,
    0x1789294e73a4e5be2e93def8b94d8aa2d]

private def packed2x11 : Fin 7 → ℕ :=
  ![0x1ce8b5ee73e2e536325b9ef53e2d7b96e, 0x1d273d4f539ef9494e8ad718ba318a5cb,
    0x1aec39ae735ad6b9d15ae31746314b96e, 0x1cf53d4e7be5253a4f7ca4a749cf53d4e,
    0x1ef73e4e7294f92a4e529f2549ef73e4e, 0x1cd739ad6b5ce6bb118ba318a5cb7456b,
    0x1ae735ad6b9cd761ca7c9527bdcf939ca]

private def pval (l : Fin 3) (b : Fin 84) : ℕ :=
  let q : Fin 12 := ⟨b.val / 7, by have := b.isLt; omega⟩
  let r : Fin 7 := ⟨b.val % 7, by omega⟩
  ![![packed0x0, packed0x1, packed0x2, packed0x3, packed0x4, packed0x5, packed0x6,
        packed0x7, packed0x8, packed0x9, packed0x10, packed0x11],
      ![packed1x0, packed1x1, packed1x2, packed1x3, packed1x4, packed1x5, packed1x6,
        packed1x7, packed1x8, packed1x9, packed1x10, packed1x11],
      ![packed2x0, packed2x1, packed2x2, packed2x3, packed2x4, packed2x5, packed2x6,
        packed2x7, packed2x8, packed2x9, packed2x10, packed2x11]]
    l q r

private def packed (l : Fin 3) (g : G) : ℤ :=
  let t : Fin 84 := ⟨g.val / 26, by have := g.isLt; omega⟩
  (((pval l t >>> (5 * (g.val % 26))) % 32 : ℕ) : ℤ) - 14

private def ticket (g : G) : Prop :=
  ∀ l : Fin 3, packed l g = correl l g ∧ (preserves l g = true ↔ packed l g = 10)

private instance instKummerTicket (g : G) : Decidable (ticket g) := by
  unfold ticket
  infer_instance

private def block (j : Fin 84) (k : Fin 26) : G :=
  ⟨(26 * j.val + k.val) % 2184, by omega⟩

private lemma check0 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 0 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check1 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 1 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check2 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 2 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check3 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 3 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check4 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 4 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check5 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 5 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check6 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 6 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check7 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 7 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check8 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 8 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check9 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 9 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check10 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 10 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma check11 :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * 11 + b.val) % 84, by omega⟩ k) := by
  intro b; fin_cases b <;> decide +kernel

private lemma certified (g : G) : ticket g := by
  let x : Fin 12 := ⟨g.val / 182, by have := g.isLt; omega⟩
  let y : Fin 7 := ⟨g.val / 26 % 7, by omega⟩; let z : Fin 26 := ⟨g.val % 26, by omega⟩
  have cover : block ⟨(7 * x.val + y.val) % 84, by omega⟩ z = g := by
    apply Fin.ext
    dsimp [block, x, y, z]; have := g.isLt; omega
  rw [← cover]
  have aux (i : Fin 12) :
    ∀ b : Fin 7, ∀ k : Fin 26, ticket (block ⟨(7 * i.val + b.val) % 84, by omega⟩ k) := by
    fin_cases i
    · exact check0
    · exact check1
    · exact check2
    · exact check3
    · exact check4
    · exact check5
    · exact check6
    · exact check7
    · exact check8
    · exact check9
    · exact check10
    · exact check11
  exact aux x y z

private def mx : Fin 3 → ℕ :=
  ![8, 8, 6]

private def equiv : G ≃ (Fin 84 × Fin 26)
    where
  toFun g := (⟨g.val / 26, by have := g.isLt; omega⟩, ⟨g.val % 26, by omega⟩)
  invFun z := block z.1 z.2
  left_inv
    g := by
    apply Fin.ext; change (26 * (g.val / 26) + g.val % 26) % 2184 = g.val
    have := g.isLt; omega
  right_inv
    z := by
    obtain ⟨a, b⟩ := z
    apply Prod.ext <;> apply Fin.ext <;> dsimp [block] <;> have := a.isLt <;>
        have := b.isLt <;>
      omega

private lemma splitSum {R : Type*} [AddCommMonoid R] (f : G → R) :
    ∑ g : G, f g = ∑ j : Fin 84, ∑ k : Fin 26, f (block j k) := by
  calc
    _ = ∑ z : Fin 84 × Fin 26, f (block z.1 z.2) :=
      Fintype.sum_equiv equiv _ _
        (by intro g; rw [show block (equiv g).1 (equiv g).2 = g from equiv.left_inv g])
    _ = _ := Fintype.sum_prod_type _

private def tallies0 : Fin 84 → ℕ × ℕ × ℕ :=
  ![(2, 0, 430), (0, 1, 343), (0, 0, 221), (0, 0, 310), (0, 0, 240), (0, 1, 332),
    (0, 0, 205), (0, 0, 256), (0, 0, 230), (0, 0, 354), (0, 0, 200), (0, 0, 251),
    (0, 0, 253), (0, 0, 294), (0, 0, 240), (0, 0, 175), (0, 0, 240), (0, 0, 294),
    (0, 0, 217), (0, 0, 289), (0, 0, 230), (0, 0, 262), (0, 0, 233), (0, 0, 265),
    (0, 2, 409), (0, 1, 434), (0, 0, 252), (0, 0, 347), (0, 0, 279), (0, 1, 399),
    (0, 0, 273), (0, 0, 249), (0, 0, 269), (0, 0, 208), (0, 0, 243), (0, 0, 254),
    (0, 0, 300), (0, 0, 238), (0, 0, 246), (0, 0, 193), (0, 0, 249), (0, 0, 270),
    (0, 2, 433), (0, 1, 400), (0, 0, 309), (0, 0, 248), (0, 0, 338), (0, 1, 392),
    (0, 0, 225), (0, 0, 243), (0, 0, 293), (0, 0, 199), (0, 0, 298), (0, 0, 238),
    (0, 0, 253), (0, 0, 256), (0, 0, 197), (0, 0, 329), (0, 0, 194), (0, 0, 267),
    (0, 0, 261), (0, 0, 222), (0, 0, 249), (0, 0, 241), (0, 0, 269), (0, 0, 254),
    (2, 0, 397), (0, 1, 355), (0, 0, 262), (0, 0, 276), (0, 0, 230), (0, 1, 356),
    (0, 0, 344), (0, 0, 295), (0, 0, 236), (2, 2, 470), (0, 0, 237), (0, 0, 294),
    (0, 0, 308), (0, 1, 308), (1, 0, 322), (1, 0, 322), (0, 1, 308), (0, 0, 308)]

private def tallies1 : Fin 84 → ℕ × ℕ × ℕ :=
  ![(1, 0, 284), (0, 1, 269), (0, 0, 204), (0, 0, 147), (0, 0, 150), (0, 0, 182),
    (0, 0, 114), (0, 0, 219), (0, 0, 149), (0, 0, 160), (0, 0, 209), (0, 0, 229),
    (0, 0, 133), (0, 0, 128), (0, 0, 132), (0, 1, 339), (0, 0, 154), (0, 0, 242),
    (0, 0, 144), (0, 0, 174), (0, 0, 178), (0, 0, 195), (0, 0, 196), (0, 0, 193),
    (0, 0, 159), (0, 0, 190), (0, 0, 224), (0, 0, 185), (0, 0, 199), (0, 0, 171),
    (0, 0, 251), (0, 0, 123), (0, 0, 115), (0, 0, 251), (0, 0, 192), (0, 0, 148),
    (0, 0, 141), (0, 0, 188), (0, 0, 187), (0, 0, 146), (0, 0, 215), (0, 1, 251),
    (0, 1, 310), (0, 0, 176), (0, 0, 175), (0, 0, 150), (0, 0, 140), (0, 0, 177),
    (0, 0, 147), (0, 0, 199), (0, 0, 218), (0, 0, 160), (0, 1, 247), (0, 0, 157),
    (0, 0, 252), (0, 0, 163), (0, 0, 201), (0, 0, 133), (0, 0, 197), (0, 0, 182),
    (1, 1, 399), (0, 0, 144), (0, 0, 156), (0, 0, 222), (0, 0, 231), (0, 0, 84),
    (0, 0, 217), (0, 0, 184), (0, 0, 244), (0, 0, 120), (0, 0, 166), (0, 0, 149),
    (0, 0, 125), (0, 0, 213), (0, 1, 223), (0, 0, 180), (1, 0, 286), (0, 0, 209),
    (0, 0, 192), (0, 1, 256), (0, 0, 170), (0, 0, 170), (1, 0, 256), (0, 0, 192)]

private def tallies2 : Fin 84 → ℕ × ℕ × ℕ :=
  ![(2, 0, 366), (0, 0, 181), (0, 0, 109), (0, 0, 197), (1, 0, 256), (0, 0, 127),
    (0, 0, 185), (0, 7, 326), (0, 1, 151), (0, 2, 159), (0, 1, 163), (0, 1, 144),
    (0, 1, 217), (0, 5, 264), (0, 2, 176), (0, 2, 164), (0, 1, 157), (0, 1, 150),
    (0, 0, 136), (0, 3, 204), (0, 2, 207), (0, 1, 134), (0, 1, 187), (0, 2, 212),
    (0, 0, 105), (0, 0, 88), (0, 4, 277), (0, 3, 253), (0, 1, 137), (0, 4, 268),
    (0, 0, 176), (0, 7, 344), (0, 2, 178), (0, 1, 123), (0, 1, 132), (0, 1, 175),
    (0, 0, 86), (0, 0, 118), (0, 4, 282), (0, 3, 237), (0, 1, 128), (0, 4, 277),
    (0, 0, 257), (0, 0, 72), (0, 0, 78), (0, 6, 295), (0, 3, 263), (0, 0, 115),
    (0, 0, 130), (0, 2, 185), (0, 3, 235), (0, 1, 131), (0, 1, 172), (0, 2, 227),
    (2, 0, 381), (0, 0, 181), (0, 0, 103), (0, 0, 188), (1, 0, 265), (0, 0, 118),
    (0, 1, 180), (0, 1, 127), (0, 2, 216), (0, 2, 158), (0, 1, 187), (0, 2, 212),
    (0, 0, 77), (0, 0, 132), (0, 4, 288), (0, 3, 226), (0, 1, 127), (0, 4, 278),
    (2, 0, 364), (0, 0, 182), (0, 0, 136), (0, 0, 171), (1, 0, 272), (0, 0, 111),
    (0, 0, 206), (1, 0, 212), (0, 0, 200), (0, 0, 200), (1, 0, 212), (1, 0, 206)]

private def tallies : Fin 3 → Fin 84 → ℕ × ℕ × ℕ :=
  ![tallies0, tallies1, tallies2]

private def prop (l : Fin 3) (b : Fin 84) : Prop :=
  let f (k : Fin 26) := packed l (block b k)
  let u := tallies l b
  (∑ k : Fin 26, if f k = 10 then 1 else 0) = u.1 ∧
    (∑ k : Fin 26, if (f k).natAbs = mx l then 1 else 0) = u.2.1 ∧
      (∑ k : Fin 26, f k ^ 2) = (u.2.2 : ℤ) ∧
        (∀ k : Fin 26, f k ≠ 10 → (f k).natAbs ≤ mx l) ∧
          (∀ k : Fin 26, (f k).natAbs = mx l → (l = 0 → f k = 8) ∧ (l = 1 → f k = -8))

private instance instKummerBlockTally (l : Fin 3) (b : Fin 84) : Decidable (prop l b) :=
  by unfold prop; infer_instance

private lemma subtotal0 (b : Fin 84) : prop 0 b := by fin_cases b <;> decide +kernel

private lemma subtotal1 (b : Fin 84) : prop 1 b := by fin_cases b <;> decide +kernel

private lemma subtotal2 (b : Fin 84) : prop 2 b := by fin_cases b <;> decide +kernel

private lemma subtotal (l : Fin 3) : ∀ b : Fin 84, prop l b := by
  fin_cases l
  · exact subtotal0
  · exact subtotal1
  · exact subtotal2

private lemma aggregates (l : Fin 3) :
    (∑ b : Fin 84, (tallies l b).1) = ![8, 4, 12] l ∧
      (∑ b : Fin 84, (tallies l b).2.1) = ![16, 8, 108] l ∧
        (∑ b : Fin 84, ((tallies l b).2.2 : ℤ)) = ![23712, 16032, 16032] l :=
  by fin_cases l <;> decide +kernel

private lemma hist (l : Fin 3) :
    ((univ : Finset G).filter fun g => packed l g = 10).card = ![8, 4, 12] l ∧
      (∀ g : G, packed l g ≠ 10 → (packed l g).natAbs ≤ mx l) ∧
        ((univ : Finset G).filter fun g => (packed l g).natAbs = mx l).card =
            ![16, 8, 108] l ∧
          (∑ g : G, packed l g ^ 2) = ![23712, 16032, 16032] l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_eq_sum_ones, sum_filter, splitSum]; simp only [(subtotal l _).1]
    exact (aggregates l).1
  · intro g; rw [← equiv.left_inv g]; exact (subtotal l (equiv g).1).2.2.2.1 (equiv g).2
  · rw [card_eq_sum_ones, sum_filter, splitSum]; simp only [(subtotal l _).2.1]
    exact (aggregates l).2.1
  · rw [splitSum]; simp only [(subtotal l _).2.2.1]; exact (aggregates l).2.2

private lemma signs (l : Fin 3) (g : G) :
    (packed l g).natAbs = mx l → (l = 0 → packed l g = 8) ∧ (l = 1 → packed l g = -8) :=
  by rw [← equiv.left_inv g]; exact (subtotal l (equiv g).1).2.2.2.2 (equiv g).2

private lemma normalized (u : K × K × K × K) : normal u ↔ ∃! g : G, mat g = u := by
  obtain ⟨a, b, c, d⟩ := u; constructor
  · intro h; refine ⟨back (a, b, c, d), reps.2 a b c d h, ?_⟩; intro g hg
    rw [← hg, (reps.1 g).2]
  · rintro ⟨g, h, _⟩; rw [← h]; exact (reps.1 g).1

private def fchar (z : K) : ℤ :=
  chi z.val

private lemma project (g : G) (x : V) :
    let (u, v, w, t) := mat g
    let (h, k) := pt x
    let n := u * h + v * k
    let m := w * h + t * k
    (if m = 0 then im g x = 13 else (im g x).val < 13 ∧ (((im g x).val : K) * m = n)) := by
  dsimp only [mat]; let z := vz g x; let n := ux g x
  have hz : z < 13 := by
    dsimp [z, vz]; split
    · unfold c; split <;> have := g.isLt <;> omega
    · omega
  have hn : ((ux g x : ℕ) : K) = (a g : K) * (pt x).1 + (b g : K) * (pt x).2 := by
    by_cases h : x.val = 13 <;> simp [ux, pt, h]
  have hd : ((vz g x : ℕ) : K) = (c g : K) * (pt x).1 + (d g : K) * (pt x).2 := by
    by_cases h : x.val = 13 <;> simp [vz, pt, h]
  rw [← hn, ← hd]; by_cases he : z = 0
  · change vz g x = 0 at he; simp [im, he]
  · have ne : ((vz g x : ℕ) : K) ≠ 0 := by
      intro eq; have e := congrArg ZMod.val eq
      change (vz g x) % 13 = 0 at e; exact he ((Nat.mod_eq_of_lt hz).symm.trans e)
    change vz g x ≠ 0 at he; simp only [ne, ↓reduceIte, im, he]
    refine ⟨Nat.mod_lt _ (by decide : 0 < 13), ?_⟩
    have b : (⟨z, hz⟩ : Fin 13) ≠ 0 := by intro h; apply he; exact congrArg Fin.val h
    have mul : (inv z : K) * (z : K) = 1 := by
      have e := invOK ⟨z, hz⟩ b
      change inv z * z % 13 = 1 at e
      rw [← Nat.cast_mul, ← ZMod.natCast_mod (inv z * z) 13, e, Nat.cast_one]
    simp only [ZMod.natCast_mod, Nat.cast_mul, mul_assoc]
    change (n : K) * ((inv z : K) * (z : K)) = (n : K); rw [mul, mul_one]

private lemma stabilizer (l : Fin 3) (g : G) :
    packed l g = 10 ↔ ∀ u : V, trc l (im g u) = 0 ↔ trc l u = 0 := by
  have h : (preserves l g = true) ↔ packed l g = 10 := (certified g l).2
  unfold preserves at h
  simp only [decide_eq_true_eq] at h
  exact h.symm

set_option maxHeartbeats 1500000 in
-- The final proof transports the predicates across all 2184 group elements.
/-- **Projective autocorrelations of three quartic traces over thirteen.**
For $\lambda=2,3,4$ on $\mathbf P^1(\mathbf F_{13})$ let
$$K_\lambda([X:Z])=\chi(XZ(X-Z)(X-\lambda Z)),$$
where $\chi$ is the quadratic character and $\chi(0)=0$. For a projective linear
transformation $g$, put $C_\lambda(g)=\sum_P K_\lambda(P)K_\lambda(gP)$, without a
normalizing factor. Each trace is supported on ten points. The correlation is ten
exactly when $g$ preserves the set of four zeros. There are $8,4,12$ such
transformations for $\lambda=2,3,4$, respectively; none has correlation minus ten.
Outside these stabilizers, the maximum absolute correlations are $8,8,6$, attained
by $16,8,108$ transformations. The extremal sign is always positive for two and
negative for three. The sums of squared correlations are $23712,16032,16032$.

Normalize each invertible matrix by scaling its first nonzero entry to one.
There are 2184 normalized matrices. Their fractional linear action includes the
point at infinity. The quartic's quadratic character is independent of the
choice of homogeneous coordinates, since it changes by a fourth power under
rescaling. The stabilizers here concern finite functions, not isomorphisms of sheaves.

Source: P. Michel, [Lectures on applied ℓ-adic cohomology](https://swc-math.github.io/aws/2016/2016MichelNotes.pdf#page=19),
§4.2.2, p. 10, and §7.1, Definition 7.1 and Example 7.3, pp. 19–20. This extended
version of the 2016 lectures supplies the character and correlation constructions.
The finite projective spectra are derived here. -/
public theorem projective_autocorrelations_of_three_quartic_kummer_traces_over_thirteen :
    let K := ZMod 13
    let pt (x : Fin 14) : K × K := if x.val = 13 then (1, 0) else (x.val, 1)
    let form (l : Fin 3) (p : K × K) :=
      p.1 * p.2 * (p.1 - p.2) * (p.1 - ((![2, 3, 4] l : ℕ) : K) * p.2)
    ∃ chi : K → ℤ,
      ∃ M : Fin 2184 → K × K × K × K,
        ∃ f : Fin 2184 → Fin 14 → Fin 14,
          (∀ x : K, chi x = if x = 0 then 0 else if ∃ y : K, y ^ 2 = x then 1 else -1) ∧
            (∀ t x : K, t ≠ 0 → chi (t ^ 4 * x) = chi x) ∧
              (∀ l x z t, form l (t * x, t * z) = t ^ 4 * form l (x, z)) ∧
                (∀ u v w t : K,
                    ((u = 1 ∨ (u = 0 ∧ v = 1)) ∧ u * t - v * w ≠ 0) ↔
                      ∃! g : Fin 2184, M g = (u, v, w, t)) ∧
                  (∀ g x,
                      let (u, v, w, t) := M g
                      let (h, k) := pt x
                      let n := u * h + v * k
                      let m := w * h + t * k
                      if m = 0 then f g x = 13
                      else (f g x).val < 13 ∧ ((f g x).val : K) * m = n) ∧
                    ∀ l : Fin 3,
                      let t (x : Fin 14) := chi (form l (pt x))
                      let c (g : Fin 2184) := ∑ x : Fin 14, t x * t (f g x)
                      let m := (![8, 8, 6] l : ℕ)
                      ((univ : Finset (Fin 14)).filter fun x => t x ≠ 0).card = 10 ∧
                        (∀ g, c g = 10 ↔ ∀ x, t (f g x) = 0 ↔ t x = 0) ∧
                          ((univ : Finset (Fin 2184)).filter fun g => c g = 10).card =
                              ![8, 4, 12] l ∧
                            (∀ g, c g ≠ 10 → (c g).natAbs ≤ m) ∧
                              ((univ : Finset (Fin 2184)).filter fun g =>
                                      (c g).natAbs = m).card =
                                  ![16, 8, 108] l ∧
                                (∑ g : Fin 2184, c g ^ 2) = ![23712, 16032, 16032] l ∧
                                  (∀ g,
                                    (c g).natAbs = m →
                                      (l = 0 → c g = 8) ∧ (l = 1 → c g = -8)) := by
  intro K pt form
  refine
    ⟨fchar, mat, im, traceOK.1, traceOK.2.2, ?_, fun u v w t => normalized (u, v, w, t),
      project, ?_⟩
  · exact scale
  · intro l t c m
    have eq (x : Fin 14) : t x = trc l x := (traceOK.2.1 l x).symm
    have sumEq (g : Fin 2184) : c g = packed l g := by
      change (∑ x : Fin 14, t x * t (im g x)) = packed l g; simp only [eq]
      exact ((certified g l).1).symm
    have hc : c = packed l := funext sumEq; have ht : t = trc l := funext eq; rw [hc, ht]
    refine
      ⟨(by decide +kernel :
            ∀ l : Fin 3, ((univ : Finset V).filter fun x => trc l x ≠ 0).card = 10)
          l,
        ?_, (hist l).1, (hist l).2.1, (hist l).2.2.1, (hist l).2.2.2, ?_⟩
    · exact stabilizer l
    · exact signs l


end QuarticKummerCorrelation
