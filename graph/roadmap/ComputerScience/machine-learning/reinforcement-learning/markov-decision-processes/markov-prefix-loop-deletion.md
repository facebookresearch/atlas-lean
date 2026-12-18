# Shortening a finite Markov chain prefix without lowering its probability

Let $\mathcal X$ be a nonempty finite set, $n=|\mathcal X|$, and let a time-homogeneous Markov chain on $\mathcal X$ have initial law $\mu$ and transition probabilities $K(y\mid x)$. For a sequence $w=(x_0,\ldots,x_{L-1})$ of $L\ge 1$ states, let its prefix probability be $p(w)=\mu(x_0)\prod_{i=0}^{L-2}K(x_{i+1}\mid x_i)$, with an empty product equal to one. If $L>n$, there exists a sequence $w'=(y_0,\ldots,y_{L'-1})$ with $1\le L'\le n$, $y_{L'-1}=x_{L-1}$, and $p(w')\ge p(w)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Li, R. Wang, and L. F. Yang, "Settling the Horizon-Dependence of Sample Complexity in Reinforcement Learning", FOCS 2021, doi:10.1109/FOCS52979.2021.00097; arXiv:2111.00633v1, Lemma 4.1, p. 11.
