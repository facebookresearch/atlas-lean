# Return tails and entrance levels

Let $T:X\to X$ be a [measurable map](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) preserving a measure $\mu$ on a [σ-finite measure space](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) $(X,\mathcal A,\mu)$. Let $Y\in\mathcal A$ satisfy $\mu(Y)<\infty$ and $\bigcup_{j\ge1}T^{-j}Y=X$ modulo $\mu$-null sets. For $\mu$-almost every $x\in X$, put $\varphi(x)=\min\{j\ge1:T^jx\in Y\}$, and write $Y^c=X\setminus Y$. Then for every integer $n\ge1$,

$$
\mu\bigl(Y\cap\{\varphi>n\}\bigr)=\mu\bigl(Y^c\cap\{\varphi=n\}\bigr).
$$

## Expansion

- Prove that for every integer $n\ge0$, $T^{-1}(Y^c\cap\{\varphi>n\})$ is the disjoint union of $Y^c\cap\{\varphi>n+1\}$ and $Y\cap\{\varphi>n+1\}$ modulo null sets (Zweimüller, 2009, §2, Lemma 1, (2.6), p. 10).
- Prove that for every $E\in\mathcal A$ and integer $n\ge0$, $T^{-n}E$ is the disjoint union modulo null sets of $T^{-(n-k)}(Y\cap\{\varphi>k\}\cap T^{-k}E)$, $0\le k\le n$, and $Y^c\cap\{\varphi>n\}\cap T^{-n}E$ (Zweimüller, 2009, §2, proof of Lemma 1, p. 10).
- Prove that for every integer $n\ge0$, $T^{-(n+1)}Y$ is the disjoint union modulo null sets of $T^{-(n-k)}(Y\cap\{\varphi=k+1\})$, $0\le k\le n$, and $Y^c\cap\{\varphi=n+1\}$ (Zweimüller, 2009, §2, proof of Lemma 1, p. 10).
- Prove that for every integer $n\ge0$, $\mu(Y)=\sum_{k=0}^n\mu(Y\cap\{\varphi=k+1\})+\mu(Y^c\cap\{\varphi=n+1\})$ (Zweimüller, 2009, §2, proof of Lemma 1, p. 10).

## Depends on

- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [What it means for a measure to be σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Proof depends on

None.

## Sources

R. Zweimüller, *Surrey Notes on Infinite Ergodic Theory*, LMS Graduate School on Ergodic Theory, University of Surrey, lecture notes revised 8 April 2009, [author-hosted notes](https://mat.univie.ac.at/~zweimueller/MyPub/SurreyNotes.pdf#page=10): §2, Lemma 1 and its proof, (2.6), p. 10.
