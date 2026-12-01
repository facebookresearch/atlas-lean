# Mechanism design

Mechanism design studies how to choose the rules of a game, with or without money, so that self-interested agents with private information reach a desired outcome in equilibrium: the revelation principle, incentive compatibility and Myerson's characterization of single-parameter mechanisms, revenue equivalence and optimal auctions, Vickrey–Clarke–Groves mechanisms, and impossibility results for bilateral trade.

The [revelation principle](revelation-principle/README.md) reduces the design problem to direct mechanisms in which truthful reporting is an equilibrium, in dominant strategies or in the Bayesian sense. With quasi-linear utilities and one-dimensional private values, [Myerson's lemma](myerson-s-lemma-and-revenue-equivalence/README.md) characterizes incentive compatibility: the allocation must be monotone, and the payments are then determined by the envelope formula up to the utility of the lowest type, which gives revenue equivalence. Integrating the payment formula against the value distribution expresses expected revenue as expected *virtual surplus*, which reduces [optimal auction design](optimal-auctions-and-virtual-valuations/README.md) to maximizing virtual valuations pointwise; for one bidder whose virtual valuation changes sign once, a posted price at the sign change is optimal. For welfare rather than revenue, [Vickrey–Clarke–Groves mechanisms](vickrey-clarke-groves-mechanisms/README.md) make truthful reporting a dominant strategy in every quasi-linear environment, and the [Myerson–Satterthwaite theorem](myerson-satterthwaite.md) shows that no Bayesian incentive-compatible, individually rational mechanism trades efficiently between a buyer and a seller with overlapping value ranges.

- [Revelation principle](revelation-principle/README.md)
- [Myerson's lemma and revenue equivalence](myerson-s-lemma-and-revenue-equivalence/README.md)
- [Optimal auctions and virtual valuations](optimal-auctions-and-virtual-valuations/README.md)
- [Vickrey–Clarke–Groves mechanisms](vickrey-clarke-groves-mechanisms/README.md)
- [Myerson–Satterthwaite theorem](myerson-satterthwaite.md)
- [Bilateral trade](bilateral-trade/README.md)
- [Screening with two types](screening-with-two-types/README.md)
- [Bilateral trade impossibility (dominant-strategy form)](bilateral-trade-impossibility.md)
- [Characterization of proper scoring rules](characterization-of-proper-scoring-rules.md)
- [Scoring rules and properness for finite outcomes](remaining-clauses-of-scoring-rules-and-properness.md)
- [Combinatorial Agency and Rational Cryptography](contracts-and-rational-cryptography/README.md)
- [Reputation Systems and Peer-to-Peer Incentives](reputation-and-peer-to-peer-incentives/README.md)
- [Characterizations of Dominant-Strategy Incentive Compatibility](dsic-characterizations/README.md)
- [Combinatorial Auctions](combinatorial-auctions/README.md)
- [Divisible Resource Allocation Mechanisms](divisible-resource-allocation/README.md)
- [Facility Location without Money](facility-location-without-money/README.md)
- [Indirect Mechanisms and Ex-Post Implementation](indirect-mechanisms-and-ex-post-implementation/README.md)
- [Ironing and Optimal Auctions for Irregular Distributions](ironing-and-irregular-distributions/README.md)
- [Online Mechanism Design](online-mechanism-design/README.md)
- [Prior-Free Digital Goods and Position Auctions](prior-free-and-position-auctions/README.md)
- [Single-Parameter Auctions](single-parameter-auctions/README.md)
- [Standard scoring rules](standard-scoring-rules/README.md)
- [Truthful scheduling and budgets](truthful-scheduling-and-budgets/README.md)

## Related topics

- [Noncooperative games](../noncooperative-games/README.md): Nash equilibrium and its existence ([Nash's theorem](../noncooperative-games/nash-s-theorem/README.md)), the solution concept that mechanisms are designed to induce.
- [Selfish routing and the price of anarchy](../noncooperative-games/selfish-routing-and-the-price-of-anarchy/README.md): how inefficient the equilibria of a given game can be, the question mechanism design answers by changing the game.
- [Correlated equilibria](../noncooperative-games/correlated-equilibria/README.md): equilibria with a mediator who sends private recommendations, the communication counterpart of direct mechanisms.
- [Social choice theory](../social-choice/README.md): aggregation of preferences without money, where the Gibbard–Satterthwaite theorem rules out nontrivial strategy-proof rules.
- [Matching markets](../matching-markets/README.md): mechanisms without money for two-sided matching with ordinal preferences and private outcomes, where Roth's impossibility theorem rules out stable mechanisms that are strategy-proof for both sides.

## Research directions

- [Menu-size complexity of revenue approximation](menu-size-complexity-of-revenue-approximation.md)
- [Optimal prophet-secretary ratio](optimal-prophet-secretary-ratio.md)

## Research bibliography, 2001–2026

An editorial selection of one hundred influential mathematical research works in mechanism design and auction theory first published in refereed form between December 2001 and November 2026, grouped by topic. It is not a citation ranking: works were chosen for the mathematical contribution they introduced and for their influence on later work, with at most one entry per result. For each work the journal or proceedings year is given, together with the first documented refereed publication when that came earlier, for example in conference proceedings or online before the journal issue. Contribution links point to pages that state the work's own results; related links point to pages for prerequisites or for results the work builds on or generalizes.

### Foundations of implementability and revenue equivalence

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296. Contribution: [Envelope theorems for arbitrary choice sets](../../Analysis/real-functions/differential-calculus/envelope-theorems-for-arbitrary-choice-sets/README.md).
- Sushil Bikhchandani, Shurojit Chatterji, Ron Lavi, Ahuva Mu'alem, Noam Nisan and Arunava Sen, "Weak Monotonicity Characterizes Deterministic Dominant‐Strategy Implementation", Econometrica 74(4) (2006), 1109–1132, doi:10.1111/j.1468-0262.2006.00695.x. Related: [Weak monotonicity and cyclic monotonicity of social choice rules](dsic-characterizations/weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md); [Implementable rules are weakly monotone; cyclic monotonicity characterizes implementability](dsic-characterizations/implementable-rules-are-weakly-monotone-cyclic-monotonicity-characterizes-implem.md).
- Michael Saks and Lan Yu, "Weak monotonicity suffices for truthfulness on convex domains", ACM Conference on Electronic Commerce (EC) (2005), 286–293, doi:10.1145/1064009.1064040. Related: [Weak monotonicity and cyclic monotonicity of social choice rules](dsic-characterizations/weak-monotonicity-and-cyclic-monotonicity-of-social-choice-rules.md); [Implementable rules are weakly monotone; cyclic monotonicity characterizes implementability](dsic-characterizations/implementable-rules-are-weakly-monotone-cyclic-monotonicity-characterizes-implem.md).
- Birgit Heydenreich, Rudolf Müller, Marc Uetz and Rakesh Vohra, "Characterization of Revenue Equivalence", Econometrica 77(1) (2009), 307–316, doi:10.3982/ecta7168. Related: [Myerson's lemma and revenue equivalence](myerson-s-lemma-and-revenue-equivalence/README.md).
- Alejandro M. Manelli and Daniel R. Vincent, "Bayesian and Dominant‐Strategy Implementation in the Independent Private‐Values Model", Econometrica 78(6) (2010), 1905–1938, doi:10.3982/ecta8025.
- Alex Gershkov, Jacob K. Goeree, Alexey I. Kushnir, Benny Moldovanu and Xianwen Shi, "On the Equivalence of Bayesian and Dominant Strategy Implementation", Econometrica 81(1) (2013), 197–220, doi:10.3982/ecta10592.
- Yeon‐Koo Che, Jinwoo Kim and Konrad Mierendorff, "Generalized Reduced‐Form Auctions: A Network‐Flow Approach", Econometrica 81(6) (2013), 2487–2520, doi:10.3982/ecta11405.
- Matthew O. Jackson and Hugo F. Sonnenschein, "Overcoming Incentive Constraints by Linking Decisions", Econometrica 75(1) (2007), 241–257, doi:10.1111/j.1468-0262.2007.00737.x.

### Implementation theory, simplicity and credibility

- Kim‐Sau Chung and Jeffrey C. Ely, "Implementation with Near‐Complete Information", Econometrica 71(3) (2003), 857–871, doi:10.1111/1468-0262.00428.
- Philippe Aghion, Drew Fudenberg, Richard T Holden, Takashi Kunimoto and Olivier Tercieux, "Subgame-Perfect Implementation Under Information Perturbations", The Quarterly Journal of Economics 127(4) (2012), 1843–1881, doi:10.1093/qje/qjs026.
- Dirk Bergemann and Stephen Edward Morris, "Robust Implementation in Direct Mechanisms", The Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937x.2009.00553.x.
- Dirk Bergemann, Stephen Edward Morris and Olivier Tercieux, "Rationalizable implementation", Journal of Economic Theory 146(3) (2011), 1253–1274, doi:10.1016/j.jet.2010.12.011.
- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243, doi:10.1257/aer.20151462.
- Navin Kartik and Olivier Tercieux, "Implementation with evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/te723. Contribution: [Implementation with evidence](indirect-mechanisms-and-ex-post-implementation/implementation-with-evidence/README.md).
- Elchanan Ben-Porath, Eddie Dekel and Barton L. Lipman, "Optimal Allocation with Costly Verification", American Economic Review 104(12) (2014), 3779, doi:10.1257/aer.104.12.3779.
- Shengwu Li, "Obviously Strategy-Proof Mechanisms", American Economic Review 107(11) (2017), 3257, doi:10.1257/aer.20160425.
- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ecta16310.
- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ecta15925.
- Philippe Jéhiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x. Related: [Indirect mechanisms and ex-post implementation](indirect-mechanisms-and-ex-post-implementation/README.md).
- Claudio Mezzetti, "Mechanism Design with Interdependent Valuations: Efficiency", Econometrica 72(5) (2004), 1617–1626, doi:10.1111/j.1468-0262.2004.00546.x.
- Yeon‐Koo Che and Jinwoo Kim, "Robustly Collusion‐Proof Implementation", Econometrica 74(4) (2006), 1063–1107, doi:10.1111/j.1468-0262.2006.00694.x.

### Robust and informationally robust mechanism design

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x.
- Kim‐Sau Chung and Jeffrey C. Ely, "Foundations of Dominant-Strategy Mechanisms", The Review of Economic Studies 74(2) (2007), 447–476, doi:10.1111/j.1467-937x.2007.00427.x.
- Dirk Bergemann, Benjamin C. Brooks and Stephen Edward Morris, "First-Price Auctions with General Information Structures: Implications for Bidding and Revenue", Econometrica 85(1) (2017), 107–143, doi:10.3982/ecta13958.
- Benjamin C. Brooks and Songzi Du, "Optimal Auction Design With Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ecta16297.
- Benjamin C. Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ecta20240.
- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "Revenue Guarantee Equivalence", American Economic Review 109(5) (2019), 1911, doi:10.1257/aer.20180773.
- Aviad Heifetz and Zvika Neeman, "On the Generic (Im)Possibility of Full Surplus Extraction in Mechanism Design", Econometrica 74(1) (2006), 213–233, doi:10.1111/j.1468-0262.2006.00654.x.
- Subir Bose and Ludovic Renou, "Mechanism Design with Ambiguous Communication Devices", Econometrica 82(5) (2014), 1853–1872, doi:10.3982/ecta10285.
- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509, doi:10.1257/000282803322156963.
- Gabriel D. Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", The Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041. First documented publication: 2018; journal issue 2019.

### Optimal and approximately optimal multidimensional revenue mechanisms

- Alejandro M. Manelli and Daniel R. Vincent, "Multidimensional mechanism design: Revenue maximization and the multiple-good monopoly", Journal of Economic Theory 137(1) (2007), 153–185, doi:10.1016/j.jet.2006.12.007.
- Sergiu Hart and Noam Nisan, "Approximate revenue maximization with multiple items", Journal of Economic Theory 172 (2017), 313–347, doi:10.1016/j.jet.2017.09.001.
- Sergiu Hart and Philip J. Reny, "Maximal revenue with multiple goods: nonmonotonicity and other observations", Theoretical Economics 10(3) (2015), 893–922, doi:10.3982/te1517.
- Constantinos Daskalakis, Alan Deckelbaum and Christos Tzamos, "Strong Duality for a Multiple-Good Monopolist", Econometrica 85(3) (2017), 735–767, doi:10.3982/ecta12618. First documented refereed publication: ACM Conference on Economics and Computation, 2015.
- Yang Cai, Constantinos Daskalakis and Seth Matthew Weinberg, "Optimal Multi-dimensional Mechanism Design: Reducing Revenue to Welfare Maximization", Annual Symposium on Foundations of Computer Science (2012), 130–139, doi:10.1109/focs.2012.88.
- Saeed Alaei, "Bayesian Combinatorial Auctions: Expanding Single Buyer Mechanisms to Many Buyers", SIAM Journal on Computing 43(2) (2014), 930–972, doi:10.1137/120878422. First documented refereed publication: Annual Symposium on Foundations of Computer Science, 2011.
- Shuchi Chawla, Jason D. Hartline, David L. Malec and Balasubramanian Sivan, "Multi-parameter mechanism design and sequential posted pricing", ACM Symposium on Theory of Computing (STOC) (2010), 311–320, doi:10.1145/1806689.1806733. Contribution: [Sequential posted-price mechanisms are truthful and approximate prophets](single-parameter-auctions/sequential-posted-price-mechanisms-are-truthful-and-approximate-prophets.md).
- Moshe Babaioff, Nicole Immorlica, Brendan Lucier and Seth Matthew Weinberg, "A Simple and Approximately Optimal Mechanism for an Additive Buyer", Journal of the ACM 67(4) (2020), 1–40, doi:10.1145/3398745. First documented refereed publication: Annual Symposium on Foundations of Computer Science, 2014.
- Yang Cai, Nikhil R. Devanur and Seth Matthew Weinberg, "A duality based unified approach to Bayesian mechanism design", ACM Symposium on Theory of Computing (STOC) (2016), 926–939, doi:10.1145/2897518.2897645.
- Paul Dütting, Zhe Feng, Harikrishna Narasimhan, David C. Parkes and Sai Srivatsa Ravindranath, "Optimal Auctions through Deep Learning: Advances in Differentiable Economics", Journal of the ACM 71(1) (2024), 1–53, doi:10.1145/3630749. First documented refereed publication: Proceedings of the 36th International Conference on Machine Learning, 2019.
- Yang Cai, Ziyun Chen and Jinzhao Wu, "Simultaneous Auctions are Approximately Revenue-Optimal for Subadditive Bidders", Annual Symposium on Foundations of Computer Science (2023), 134–147, doi:10.1109/focs57990.2023.00017.

### Auction formats, equilibrium and efficient auctions

- Philip J. Reny and Shmuel Zamir, "On the Existence of Pure Strategy Monotone Equilibria in Asymmetric First‐Price Auctions", Econometrica 72(4) (2004), 1105–1125, doi:10.1111/j.1468-0262.2004.00527.x.
- Philip J. Reny, "On the Existence of Monotone Pure‐Strategy Equilibria in Bayesian Games", Econometrica 79(2) (2011), 499–553, doi:10.3982/ecta8934.
- Motty Perry and Philip J. Reny, "An Efficient Auction", Econometrica 70(3) (2002), 1199–1212, doi:10.1111/1468-0262.00322. Related: [Vickrey–Clarke–Groves mechanisms](vickrey-clarke-groves-mechanisms/README.md).
- Lawrence M. Ausubel, "An Efficient Ascending-Bid Auction for Multiple Objects", American Economic Review 94(5) (2004), 1452, doi:10.1257/0002828043052330. Related: [The adaptive clinching auction with public budgets](truthful-scheduling-and-budgets/the-adaptive-clinching-auction-with-public-budgets.md).
- Lawrence Marc Ausubel and Paul Milgrom, "Ascending Auctions with Package Bidding", Frontiers of Theoretical Economics (B.E. Journals in Theoretical Economics) 1(1) (2002), Article 1, doi:10.2202/1534-5955.1019. First documented refereed publication: Frontiers of Theoretical Economics, 2002.
- Robert Day and Paul Milgrom, "Core-selecting package auctions", International Journal of Game Theory 36(3) (2008), 393, doi:10.1007/s00182-007-0100-7. First documented publication: online 2007-07-06; journal issue 2008.
- Paul Milgrom and Ilya Segal, "Clock Auctions and Radio Spectrum Reallocation", Journal of Political Economy 128(1) (2020), 1–31, doi:10.1086/704074.
- Lawrence Marc Ausubel, Peter Cramton, Marek Pycia, Marzena J. Rostek and Marek Weretka, "Demand Reduction and Inefficiency in Multi-Unit Auctions", The Review of Economic Studies 81(4) (2014), 1366–1400, doi:10.1093/restud/rdu023.
- Charles Zhoucheng Zheng, "Optimal Auction with Resale", Econometrica 70(6) (2002), 2197–2224, doi:10.1111/1468-0262.00374.
- Benjamin Edelman, Michael Ostrovsky and Michael H. Schwarz, "Internet Advertising and the Generalized Second-Price Auction: Selling Billions of Dollars Worth of Keywords", American Economic Review 97(1) (2007), 242–259, doi:10.1257/000282807780323523. Contribution: [Existence of a locally envy-free equilibrium of the generalized second-price auction](prior-free-and-position-auctions/existence-of-a-locally-envy-free-equilibrium-of-the-generalized-second-price-auc.md).
- Hal R. Varian, "Position auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002. First documented publication: online 2006-11-16; journal issue 2007.
- Dirk Bergemann and Juuso Välimäki, "Information Acquisition and Efficient Mechanism Design", Econometrica 70(3) (2002), 1007–1033, doi:10.1111/1468-0262.00317.
- Stephan Lauermann and Andre Speit, "Bidding in Common-Value Auctions with an Unknown Number of Competitors", Econometrica 91(2) (2023), 493–527, doi:10.3982/ecta17793.

### Dynamic mechanisms and limited commitment

- Dirk Bergemann and Juuso Välimäki, "The Dynamic Pivot Mechanism", Econometrica 78(2) (2010), 771–789, doi:10.3982/ecta7260. Contribution: [The dynamic pivot (dynamic VCG) mechanism](online-mechanism-design/the-dynamic-pivot-dynamic-vcg-mechanism.md).
- Susan Athey and Ilya Segal, "An Efficient Dynamic Mechanism", Econometrica 81(6) (2013), 2463–2485, doi:10.3982/ecta6995.
- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ecta10269. Related: [The dynamic pivot (dynamic VCG) mechanism](online-mechanism-design/the-dynamic-pivot-dynamic-vcg-mechanism.md).
- Simon Board and Andrzej Skrzypacz, "Revenue Management with Forward-Looking Buyers", Journal of Political Economy 124(4) (2016), 1046–1087, doi:10.1086/686713.
- Péter Eső and Balázs Szentes, "Optimal Information Disclosure in Auctions and the Handicap Auction", The Review of Economic Studies 74(3) (2007), 705–731, doi:10.1111/j.1467-937x.2007.00442.x.
- Qingmin Liu, Konrad Mierendorff, Xianwen Shi and Weijie Zhong, "Auctions with Limited Commitment", American Economic Review 109(3) (2019), 876, doi:10.1257/aer.20170882.
- MohammadTaghi Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive limited-supply online auctions", ACM Conference on Electronic Commerce (EC) (2004), 71–80, doi:10.1145/988772.988784. Related: [Online mechanism with arrival and departure types](online-mechanism-design/online-mechanism-with-arrival-and-departure-types.md); [Agent-independent price schedules give truthful online mechanisms](online-mechanism-design/agent-independent-price-schedules-give-truthful-online-mechanisms.md).
- Sham M. Kakade, Ilan Lobel and Hamid Nazerzadeh, "Optimal Dynamic Mechanism Design and the Virtual-Pivot Mechanism", Operations Research 61(4) (2013), 837–854, doi:10.1287/opre.2013.1194. Related: [The dynamic pivot (dynamic VCG) mechanism](online-mechanism-design/the-dynamic-pivot-dynamic-vcg-mechanism.md).

### Bargaining and bilateral trade

- Muhamet Yildiz, "Bargaining without a Common Prior—An Immediate Agreement Theorem", Econometrica 71(3) (2003), 793–811, doi:10.1111/1468-0262.00426.
- Raymond J. Deneckere and Meng‐Yu Liang, "Bargaining with Interdependent Values", Econometrica 74(5) (2006), 1309–1364, doi:10.1111/j.1468-0262.2006.00706.x.
- Johannes Hörner and Nicolas Vieille, "Public vs. Private Offers in the Market for Lemons", Econometrica 77(1) (2009), 29–69, doi:10.3982/ecta6917.
- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656, doi:10.1257/aer.104.2.656. Contribution: [Outside options and the failure of the Coase conjecture](optimal-auctions-and-virtual-valuations/outside-options-and-the-coase-conjecture/README.md).
- Alexander Wolitzky, "Reputational Bargaining With Minimal Knowledge of Rationality", Econometrica 80(5) (2012), 2047–2087, doi:10.3982/ecta9865.
- S. Nageeb Ali, Navin Kartik and Andreas Kleiner, "Sequential Veto Bargaining with Incomplete Information", Econometrica 91(4) (2023), 1527–1562, doi:10.3982/ecta20658.
- Dilip Abreu and Mihai Manea, "Bargaining and Exclusion with Multiple Buyers", Econometrica 92(2) (2024), 429–465, doi:10.3982/ecta19675.
- Yuan Qing Deng, Jieming Mao, Balasubramanian Sivan and Kangning Wang, "Approximately efficient bilateral trade", ACM Symposium on Theory of Computing (STOC) (2022), 718–721, doi:10.1145/3519935.3520054.
- Yang Cai and Jinzhao Wu, "On the Optimal Fixed-Price Mechanism in Bilateral Trade", ACM Symposium on Theory of Computing (STOC) (2023), 737–750, doi:10.1145/3564246.3585171.
- Shahar Dobzinski and Ariel Shaulker, "Bilateral Trade with Correlated Values", ACM Symposium on Theory of Computing (STOC) (2024), 237–246, doi:10.1145/3618260.3649659.

### Algorithmic mechanism design: truthful approximation and complexity

- Ron Lavi and Chaitanya Swamy, "Truthful and Near-Optimal Mechanism Design via Linear Programming", Journal of the ACM 58(6) (2011), 1–24, doi:10.1145/2049697.2049699. First documented refereed publication: Annual Symposium on Foundations of Computer Science, 2005. Contribution: [Lavi–Swamy: LP-based truthful-in-expectation mechanisms](combinatorial-auctions/lavi-swamy-lp-based-truthful-in-expectation-mechanisms.md).
- Shahar Dobzinski, Noam Nisan and Michael Schapira, "Truthful randomized mechanisms for combinatorial auctions", Journal of Computer and System Sciences 78(1) (2012), 15–25, doi:10.1016/j.jcss.2011.02.010. First documented refereed publication: Proceedings of the 38th Annual ACM Symposium on Theory of Computing, 2006.
- Shahar Dobzinski, "Breaking the Logarithmic Barrier for Truthful Combinatorial Auctions with Submodular Bidders", SIAM Journal on Computing 50(3) (2019), STOC16–1–STOC16–17, doi:10.1137/16m1088594. First documented refereed publication: ACM Symposium on Theory of Computing, 2016.
- Sepehr Assadi, Thomas Keßelheim and Sahil Singla, "Improved Truthful Mechanisms for Subadditive Combinatorial Auctions: Breaking the Logarithmic Barrier", Society for Industrial and Applied Mathematics eBooks (2021), 653–661, doi:10.1137/1.9781611976465.40.
- Christos H. Papadimitriou, Michael Schapira and Yaron Singer, "On the Hardness of Being Truthful", Annual Symposium on Foundations of Computer Science (2008), 250–259, doi:10.1109/focs.2008.54.
- Jason D. Hartline and Brendan Lucier, "Bayesian algorithmic mechanism design", ACM Symposium on Theory of Computing (STOC) (2010), 301–310, doi:10.1145/1806689.1806732.
- George Christodoulou, Elias Koutsoupias and Annamária Kovács, "A Proof of the Nisan–Ronen Conjecture", Journal of the ACM 73(1) (2026), 1–43, doi:10.1145/3785408. First documented refereed publication: ACM Symposium on Theory of Computing, 2023.
- Noam Nisan and Ilya Segal, "The communication requirements of efficient allocations and supporting prices", Journal of Economic Theory 129(1) (2006), 192–224, doi:10.1016/j.jet.2004.10.007.
- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", Annual Symposium on Foundations of Computer Science (2007), 94–103, doi:10.1109/focs.2007.66.
- Tim Roughgarden, "Transaction Fee Mechanism Design", Journal of the ACM 71(4) (2024), 1–25, doi:10.1145/3674143. First documented refereed publication: Proceedings of the 22nd ACM Conference on Economics and Computation, 2021.

### Simple, prior-independent and learning-based auction design

- Jason D. Hartline and Tim Roughgarden, "Simple versus optimal mechanisms", ACM Conference on Electronic Commerce (EC) (2009), 225–234, doi:10.1145/1566374.1566407.
- Peerapong Dhangwatnotai, Tim Roughgarden and Qiqi Yan, "Revenue maximization with a single sample", Games and Economic Behavior 91 (2014), 318–333, doi:10.1016/j.geb.2014.03.011. First documented refereed publication: ACM Conference on Electronic Commerce, 2010.
- Richard J. Cole and Tim Roughgarden, "The sample complexity of revenue maximization", ACM Symposium on Theory of Computing (STOC) (2014), 243–252, doi:10.1145/2591796.2591867.
- Robert Kleinberg and Seth Matthew Weinberg, "Matroid prophet inequalities and applications to multi-dimensional mechanism design", Games and Economic Behavior 113 (2014), 97–115, doi:10.1016/j.geb.2014.11.002. First documented refereed publication: ACM Symposium on Theory of Computing, 2012.
- Michal Feldman, Nick Gravin and Brendan Lucier, "Combinatorial Auctions via Posted Prices", ACM-SIAM Symposium on Discrete Algorithms (SODA) (2014), 123–135, doi:10.1137/1.9781611973730.10.
- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Non-Stochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20m1323850. First documented refereed publication: Proceedings of the 58th IEEE Symposium on Foundations of Computer Science, 2017.
- Saeed Alaei, Jason D. Hartline, Rad Niazadeh, Emmanouil Pountourakis and Yuan Yang, "Optimal auctions vs. anonymous pricing", Games and Economic Behavior 118 (2018), 494–510, doi:10.1016/j.geb.2018.08.003. First documented refereed publication: Annual Symposium on Foundations of Computer Science, 2015.
- Mark Braverman, Jieming Mao, Jon Schneider and Seth Matthew Weinberg, "Selling to a No-Regret Buyer", ACM Conference on Economics and Computation (EC) (2018), 523–538, doi:10.1145/3219166.3219233.
- Jason D. Hartline, Aleck Johnsen and Yingkai Li, "Benchmark Design and Prior-independent Optimization", Annual Symposium on Foundations of Computer Science (2020), 294–305, doi:10.1109/focs46700.2020.00036.

### Efficiency of non-truthful auctions and autobidding

- George Christodoulou, Annamária Kovács and Michael Schapira, "Bayesian Combinatorial Auctions", Journal of the ACM 63(2) (2016), 1–19, doi:10.1145/2835172. First documented refereed publication: Lecture notes in computer science, 2008. Related: [Smooth auctions have bounded price of anarchy; first-price auctions achieve 1 − 1/e](single-parameter-auctions/smooth-auctions-have-bounded-price-of-anarchy-first-price-auctions-achieve-1-1-e.md).
- Kshipra Bhawalkar and Tim Roughgarden, "Welfare Guarantees for Combinatorial Auctions with Item Bidding", ACM-SIAM Symposium on Discrete Algorithms (SODA) (2011), 700–709, doi:10.1137/1.9781611973082.55.
- Tim Roughgarden, "The Price of Anarchy in Games of Incomplete Information", ACM Transactions on Economics and Computation 3(1) (2015), 1–20, doi:10.1145/2737816. First documented refereed publication: ACM Conference on Electronic Commerce, 2012.
- Vasilis Syrgkanis and Eva Tardos, "Composable and efficient mechanisms", ACM Symposium on Theory of Computing (STOC) (2013), 211–220, doi:10.1145/2488608.2488635. Contribution: [Smooth auctions have bounded price of anarchy; first-price auctions achieve 1 − 1/e](single-parameter-auctions/smooth-auctions-have-bounded-price-of-anarchy-first-price-auctions-achieve-1-1-e.md).
- Michal Feldman, Hu Fu, Nick Gravin and Brendan Lucier, "Simultaneous auctions are (almost) efficient", ACM Symposium on Theory of Computing (STOC) (2013), 201–210, doi:10.1145/2488608.2488634.
- Yaonan Jin and Pinyan Lu, "First Price Auction is 1-1/e^2 Efficient", Journal of the ACM 70(5) (2023), 1–86, doi:10.1145/3617902. First documented refereed publication: Annual Symposium on Foundations of Computer Science, 2022.
- Santiago Balseiro, Yuan Qing Deng, Jieming Mao, Vahab Mirrokni and Song Zuo, "The Landscape of Auto-Bidding Auctions: Value Versus Utility Maximization", ACM Conference on Economics and Computation (EC) (2021), 132–133, doi:10.1145/3465456.3467607.
- Vincent Conitzer, Christian Kroer, Eric Sodomka and Nicolás E. Stier‐Moses, "Multiplicative Pacing Equilibria in Auction Markets", Operations Research 70(2) (2022), 963–989, doi:10.1287/opre.2021.2167. First documented publication: online 2021-12-13; journal issue 2022. An earlier conference version was accepted at Web and Internet Economics (WINE), 2018.
