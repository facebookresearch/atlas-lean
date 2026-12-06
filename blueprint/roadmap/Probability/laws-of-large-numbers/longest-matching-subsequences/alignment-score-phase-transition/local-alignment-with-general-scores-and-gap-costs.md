# Local alignment with general scores and gap costs

Use two independent sequences of i.i.d. letters drawn from the same law on a finite alphabet. Score an aligned pair $(x,y)$ by a real number $s(x,y)$ and subtract $w(k)$ for a gap of length $k$, with nonnegative gap costs, $w(0)=0$, and $w(j+k)\le w(j)+w(k)$. Count initial and terminal gaps in a global alignment. In equation (20) of Arratia and Waterman, the total score is the sum over aligned pairs minus the two rows' gap costs. If primitive gap charges are given instead, their minimum over all splits of the gap gives the effective subadditive cost used in (20).

Write $S_t$ for the optimal global score on two length-$t$ prefixes, and $M_n$ for the maximum over pairs of nonempty contiguous regions. Concatenating alignments gives the growth constant $a=\lim_t\mathbb E[S_t]/t$. Theorem 1′ uses symmetric $s$: if $a>0$, $M_n/n$ tends in probability to $a$; if $a<0$, the logarithmic conclusion is the window (9), with $b$ defined from the upper-tail rate of this score. The nontrivial logarithmic window uses a positive pair score attainable under the letter law; when no such score exists, no alignment has a positive score. Theorem 2′ supplies exponential upper-tail decay for $q>a$. These statements do not assert a separating line for an arbitrary space of scoring functions.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Is Alignment](is-alignment.md)
- [Window](window.md)

## Proof depends on

- [Azuma's inequality](../../../concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Functions of disjoint blocks of independent random variables](../../../foundations/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)

## Expansion

Separate the effective gap cost and concatenation arguments from the probabilistic results. For Theorem 2′, track the effect of changing one pair of input letters: a feasible replacement either keeps the alignments with new pair scores or deletes the affected letters using gap subadditivity. Treat the case of a constant score separately. In the logarithmic regime, record precisely where symmetry is needed when exchanging unequal window lengths. State the large-deviation estimate and the two growth conclusions on separate pages.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225, Section 4, equation (20) and Theorems 1′ and 2′ (pp. 212–214).
