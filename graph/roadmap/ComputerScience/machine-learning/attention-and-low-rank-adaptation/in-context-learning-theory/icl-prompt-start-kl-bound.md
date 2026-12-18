# A lower bound on the pretraining start law bounds the prompt-start KL cost

Fix an integer $k\ge 1$, a finite nonempty hidden state set $\mathcal H$, and a finite nonempty token alphabet $\mathcal A$. Let $P_*$ be the length-$k$ observation law of the target-concept hidden Markov model with initial hidden state law $\pi_*$. Let $Q$ be the law of one length-$k$ prompt demonstration obtained by using a possibly different initial hidden state law on $\mathcal H$ but the same transitions and emissions. Suppose $\pi_*(h)\ge c_8>0$ for every $h\in\mathcal H$. With natural logarithms and $\mathrm{KL}(Q\|P_*)=\sum_{w\in\mathcal A^k:Q(w)>0}Q(w)\log(Q(w)/P_*(w))$, taking a positive mass divided by zero to contribute $+\infty$, one has

$$
\mathrm{KL}(Q\|P_*)\le \log(1/c_8).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. M. Xie, A. Raghunathan, P. Liang, and T. Ma, "An Explanation of In-context Learning as Implicit Bayesian Inference", ICLR (2022), arXiv:2111.02080v6, Appendix D, equations (83)–(88), pp. 21–22.
