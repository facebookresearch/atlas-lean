# Rational pruning bounds for Jukes–Cantor site likelihoods

Fix a finite rooted tree with leaves $a,b,c$, one observed base in $B=\{A,C,G,T\}$ at each leaf
and a uniform root distribution. Assign nonnegative real weights $W_e(i,j)$ to transitions
from $i\in B$ to $j\in B$ along each edge $e$ directed away from the root. At a leaf $w$,
let $f_w^W(i)$ be $1$ if its observed base is $i$ and $0$ otherwise. At internal vertices $w$
use the recursion

$$
f_w^W(i)=\prod_{e=(w,d)}\sum_{j\in B}W_e(i,j)f_d^W(j),
\qquad F(W)=\tfrac14\sum_{i\in B} f_{\mathrm{root}}^W(i),
$$

where the product runs over the children $d$ of $w$. Both $f_w^W(i)$ and $F(W)$ are
nondecreasing in each entry of each edge matrix, without a row sum constraint.

Give each edge a positive rational length $t$. For that edge let $x=4t/3$ and choose an integer
$n>x$. The rational numbers $u=(1-x/n)^n$ and $v=(1+x/n)^{-n}$ satisfy

$$
0<u\le e^{-x}\le v<1.
$$

Define the lower and upper weights on this edge by

$$
[W_e^-(i,j),W_e^+(i,j)]=
\begin{cases}
\left[(1+3u)/4,(1+3v)/4\right] & i=j,\\
\left[(1-v)/4,(1-u)/4\right] & i\ne j.
\end{cases}
$$

For the unit-rate Jukes–Cantor model, let $L$ be the sum over internal base assignments of
$1/4$ times the product of the edge transition probabilities, with leaf bases fixed as observed.
The two rational pruning values satisfy $0<F(W^-)\le L\le F(W^+)$. The integer $n$ may vary
from edge to edge.

## Depends on

- [Jukes–Cantor transition probability](../../substitution-models/jukes-cantor-model/jc-prob.md)
- [Felsenstein's pruning recursion](prune.md)
- [Site likelihood of a phylogenetic tree](likelihood.md)

## Proof depends on

- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- Mathlib's `Real.exp_nat_mul` and `Real.exp_neg`.
- [The site likelihood by pruning](likelihood-eq-sum-prune.md)

## Expansion

- Source check: compare the conditional likelihood recursion with Felsenstein (1981), pp. 368–376.

## Sources

- J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, Journal of Molecular Evolution 17 (1981), 368–376 (pruning convention).
- Mathlib v4.36.0, `Real.add_one_le_exp`, `Real.exp_nat_mul` and `Real.exp_neg` (exponential inequalities and identities). The rational pruning bounds are derived here.
