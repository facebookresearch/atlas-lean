# Fixed-pi GTR model is uniformization stable

This page concerns the general time-reversible model with one fixed stationary distribution $\pi$. It asks whether subtracting the identity from each Markov matrix $e^{Qt}$ of the model gives back a rate matrix of the same model.

**Setting.** Let $\mathcal L_n$ be the $n\times n$ zero row sum matrices and $\mathcal L_n^+$ the rate matrices, which are the zero row sum matrices with non-negative off-diagonal entries. A set $\mathcal M\subseteq\mathcal L_n^+$ of rate matrices is *uniformization stable* if $e^{Qt}-I_n\in\mathcal M$ for all $Q\in\mathcal M$ and $t\ge0$. Here $e^{Qt}$ is the matrix exponential and $I_n$ is the $n\times n$ identity matrix. For a strictly positive distribution $\pi=(\pi_1,\dots,\pi_n)$, with each $\pi_i>0$ and $\sum_i\pi_i=1$, let $D(\pi)=\mathrm{diag}(\pi)$. A rate matrix $Q=(q_{ij})$ is time-reversible with respect to $\pi$ if it satisfies detailed balance $\pi_iq_{ij}=\pi_jq_{ji}$, i.e. $D(\pi)Q=Q^TD(\pi)$. Define

$$\mathrm{GTR}_\pi=\{Q\in\mathcal L_n: D(\pi)Q=Q^TD(\pi)\},\qquad \mathrm{GTR}_\pi^+=\mathrm{GTR}_\pi\cap\mathcal L_n^+.$$

**Theorem.** For each $\pi$, $\mathrm{GTR}_\pi^+$ is uniformization stable: $e^{Qt}-I_n\in\mathrm{GTR}_\pi^+$ for all $Q\in\mathrm{GTR}_\pi^+$, $t\ge0$.

## Depends on

- [Uniformization stability is equivalent to a Jordan algebra](uniformization-stability-is-equivalent-to-a-jordan-algebra.md)

## Proof depends on

- [Uniformization stability is equivalent to a Jordan algebra](uniformization-stability-is-equivalent-to-a-jordan-algebra.md)

## Expansion

For any fixed $D\in\mathrm{Mat}_n(\mathbb R)$, the set $\mathrm{Comm}^T(D)=\{A: DA=A^TD\}$ is a Jordan subalgebra of $\mathrm{Mat}_n(\mathbb R)$, that is, it is closed under the Jordan product $AB+BA$. For $A,B\in\mathrm{Comm}^T(D)$, $D(AB+BA)=(A^TB^T+B^TA^T)D=(AB+BA)^TD$, so the Jordan product stays in the set (the ordinary product does not, which is why GTR is not a Lie–Markov model). Hence $\mathrm{GTR}_\pi=\mathrm{Comm}^T(D(\pi))\cap\mathcal L_n$ is a Jordan algebra. $\mathrm{GTR}_\pi$ is spanned by its own rate matrices $\hat L_{ij}=\pi_jL_{ij}+\pi_iL_{ji}$, where the elementary rate matrix $L_{ij}$ has $1$ in position $ij$, $-1$ in position $ii$ and zeros elsewhere. It is therefore the minimal subspace of the linear model $\mathrm{GTR}_\pi^+$, and the equivalence theorem gives the result.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Theorem 3.3.
