# Is PCWT conditional of invariant

Let $V$ be a finite set and let $E_i$, $i\in V$, be
finite nonempty sets, each with all subsets measurable. Let $\mu$ be a probability measure on
$\prod_{i\in V}E_i$ that is [PCWT](../../../../Probability/hypothesis-testing/recursive-independence-testing/is-pcwt.md) with respect to counting measure on each $E_i$: every cell has
positive mass, and $\mu$ satisfies composition and weak transitivity. Let $T\subseteq V$ and
$K=V\setminus T$. Every assignment $t$ of the coordinates in $T$ has positive mass; let $\kappa_t$
be the conditional law of the coordinates in $K$ given that those in $T$ equal $t$. Suppose that the
laws $\kappa_t$ have the same conditional independencies: for all assignments $t,u$ of $T$ and all
pairwise disjoint $A,B,C\subseteq K$, the blocks $A$ and $B$ are [conditionally independent given](../../../../Probability/hypothesis-testing/recursive-independence-testing/block-ci.md) $C$
under $\kappa_t$ if and only if they are under $\kappa_u$. Then, for every assignment $t$ of $T$,
$\kappa_t$ is PCWT with respect to counting measure on the coordinates in $K$.

Here, writing $X \perp Y \mid Z$ when the blocks $X$ and $Y$ are conditionally independent given
$Z$, composition means that, for pairwise disjoint blocks of coordinates $A$, $B$, $C$, $S$, if
$A \perp B \mid S$ and $A \perp C \mid S$ then $A \perp B \cup C \mid S$; and weak transitivity
means that, for pairwise disjoint $A$, $B$, $S$ and a single coordinate $k$ outside them, if
$A \perp B \mid S$ and $A \perp B \mid S \cup \{k\}$ then $A \perp \{k\} \mid S$ or
$\{k\} \perp B \mid S$.

Peña, Nilsson, Björkegren and Tegnér's Theorem 5 (second claim) assumes only composition and weak
transitivity of the joint law and concludes them for the conditional laws; the positivity of the
joint law is assumed here and that of the conditional laws is derived here.

## Remarks

The source's claims beyond the statement above. Peña, Nilsson, Björkegren and Tegnér note that the assumption that the conditional
laws share their conditional independencies cannot be dropped, since context-specific
independencies may violate composition or weak transitivity. Their example is the law of four
binary variables $X$, $Y$, $W$, $Z$ in which $X$, $Y$ and $W$ are independent fair bits and $Z$ is
the exclusive or of $X$ and $Y$ when $W = 0$ and their inclusive or when $W = 1$: the joint law
satisfies composition, but its conditional law given $W = 0$ does not (Section 4, p. 5).

## Sources

- J. M. Peña, R. Nilsson, J. Björkegren and J. Tegnér, *Identifying the relevant nodes without learning the model*, Proceedings of the Twenty-Second Conference on Uncertainty in Artificial Intelligence (UAI 2006), Theorem 5, second claim (arXiv:1206.6847v1, Section 4, p. 5).
