# A unit residue makes a unimodular pair elementary trivial

Let $A$ be a commutative ring, $\mathfrak q$ an ideal and $(a,b)\in W_{\mathfrak q}(A)$. If $a$ is congruent to a unit modulo $bA$, or $b$ is congruent to a unit modulo $aA$, then $(a,b)\sim_{\mathfrak q}(1,0)$.

## Proof sketch

If $a=u-tb$ for a unit $u$, first change $a$ to $u$. Then change $b$ to $1-u$ with coefficient $u^{-1}(1-b-u)\in\mathfrak q$, change the first coordinate to $1$, and change the second to $0$. If $b=u+ta$, set $q=1-a\in\mathfrak q$: change $b$ to $bq$ with coefficient $-b\in\mathfrak q$, then to $uq$ with coefficient $-tq\in\mathfrak q$. Adding $u^{-1}$ times that second coordinate makes the first coordinate $1$, after which the second coordinate is removed. Each step is an allowed elementary move.

## Depends on

- [Relative unimodular pairs](relative-unimodular-pairs.md)
- [Relative elementary equivalence of unimodular pairs](relative-elementary-pair-equivalence.md)

## Proof depends on

- [Elementary pair moves preserve relative unimodularity](elementary-pair-moves-preserve-unimodularity.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Lemma 2.2(b), complete two-case proof, printed p.66; §2 permits arbitrary commutative rings and ideals.
