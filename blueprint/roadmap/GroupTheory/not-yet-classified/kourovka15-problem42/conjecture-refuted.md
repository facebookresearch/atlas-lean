# Conjecture refuted

Claimed not to hold (unrefereed): For every field k, k[F] is a domain (F is locally indicable, hence
right-orderable, the fact the Kourovka comment invokes), and F is nonamenable (Kourovka 12.20,
v50). Kielak, Theorem A.1: if KG has no zero divisors and KG is an Ore domain, then G is
amenable. So for every field k there are nonzero a, b in k[F] with a k[F] meeting b k[F] only in
0. The repo's SatisfiesOreCondition allows one of u, v to be zero, but in a domain a\*u = b\*v
with a, b nonzero and (u, v) not both zero forces both u and v nonzero and a\*u nonzero. The
weakening only changes the trivial cases a = 0 or b = 0, which hold with (u, v) = (1, 0) or (0,
1). Hence SatisfiesOreCondition(k[F]) is exactly the right Ore condition, which fails. The
target quantifies over all k : Type with Field k, so k = Q refutes it. Kielak's appendix writes
the Ore condition with a misprinted side ('at = bs', which is satisfied trivially by t = s, b =
a), but his proof uses the classical skew field of fractions, i.e. the standard one-sided Ore
condition. Left and right versions agree for group algebras via the anti-involution g -> g^-1.
ThompsonGroupF in the imported statement is the standard Cannon-Floyd-Parry presentation < A, B |
[AB^-1, A^-1 B A], [AB^-1, A^-2 B A^2]>, so it is Thompson's F. The Notebook (v48 to v50) leaves
15.42 itself unmarked; the resolution follows from 12.20 being marked solved together with the
editors' own 2026 comment that 15.42 is equivalent to 12.20. This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: E. I. Khukhro and V.
D. Mazurov (eds.), Unsolved Problems in Group Theory. The Kourovka Notebook, arXiv:1401.0300v50
(2 Nov 2026), Problems 15.42 and 12.20, https://arxiv.org/abs/1401.0300v50; L. Bartholdi,
Amenability of groups is characterized by Myhill's Theorem, with an appendix by D. Kielak,
arXiv:1605.09133v2 (2016), Appendix A, Theorem A.1, https://arxiv.org/abs/1605.09133v2; S.-H.
Kim and Y. Lodha, A note on the proof of nonamenability of F, arXiv:2610.18360 (2026),
https://arxiv.org/abs/2610.18360. Moved from `OpenConjectures/GroupTheory/Kourovka15Problem42`.
