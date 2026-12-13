# Numerical coefficient for the sunflower threshold comparison

The coefficient is the real number $C=2^{14}=16384$. It is $16$ times the coefficient
$2^{10}$ in the uniform threshold of Kupavskii and Zakharov. It depends on neither the
width nor the petal count, ground set or family.

## Deriving a choice for bounded-width families

The [Alweiss–Lovett–Wu–Zhang theorem](theorem-1-4.md) does not specify its absolute constant.
The following deduction explains why the number above is one possible choice; it is not a
value quoted from that theorem.

Let $r\ge3$ and $w\ge2$ be natural numbers and put $L=\log_{1.9}w$, where
$\log_b x=\ln(x)/\ln(b)$. Then $\log_2(wr)\le L+r\le r^2 L$. The inequalities
$1.9^{17}<2^{16}$ and $1.9<(17/16)^{16}$ give $L\ge\log_{1.9}2>17/16$ and
$16\log_{1.9} L>1$. Hence the [strict numerical comparison](uniform-threshold-lt-lower-bound.md)

$$ (2^{10} r\log_2(wr))^w < (2^{14} r^3 L\log_{1.9}L)^w $$

holds even at $w=2$. A family with **at least** the right-hand number of members therefore
has **more than** the left-hand number, as required by (1) of Kupavskii and Zakharov for
a family of distinct sets of size **exactly** $w$.

For distinct subsets of a finite ground set $X$ with sizes **at most** $w$, adjoin to each
member $A$ exactly $w-|A|$ fresh points used by no other member. The enlarged ground set
is finite. Restriction to $X$ recovers $A$, so padding is injective and the new uniform
family has the original cardinality. By (1) it contains an $r$-sunflower. No fresh point
belongs to two distinct padded members, so neither their pairwise intersections nor the
intersection of all $r\ge2$ selected members contains a fresh point. Restriction thus
recovers $r$ distinct original members with every pairwise intersection equal to their
common intersection. This last conclusion uses the uniform sunflower theorem, not just
the inequality between thresholds.

## Sources

- Ryan Alweiss, Shachar Lovett, Kewen Wu, and Jiapeng Zhang, [*Improved bounds for the sunflower lemma*](https://arxiv.org/abs/1908.08483v3), Annals of Mathematics 194 (3), 2021, Theorem 1.4 and the following logarithm convention; §1.1 for private padding. The existential bound is adapted in the [AnnalsChallenge](https://github.com/ImperialCollegeLondon/AnnalsChallenge) and the lean-eval problem `annals_improved_bounds_sunflower_lemma`.
- Andrey Kupavskii and Dmitrii Zakharov, [*Spread approximations for forbidden intersections problems*](https://arxiv.org/abs/2203.13379v3), §2, p. 5, equation (1) and the sentence following it.
