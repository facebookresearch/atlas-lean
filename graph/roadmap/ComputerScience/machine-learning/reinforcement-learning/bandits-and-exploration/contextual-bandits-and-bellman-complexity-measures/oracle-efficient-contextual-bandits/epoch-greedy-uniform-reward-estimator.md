# Uniform exploration reward estimator

**Lemma.** Let $K\ge1$ be an integer, let $\mathcal X$ be a nonempty measurable context space, and let $(X,\mathbf r)$ have a probability law on $\mathcal X\times[0,1]^K$. Let $A$ be uniform on $\{1,\ldots,K\}$, independent of $(X,\mathbf r)$. The observed reward is $r_A$, where $r_a$ denotes coordinate $a$ of $\mathbf r$. For a measurable policy $h:\mathcal X\to\{1,\ldots,K\}$, with the discrete sigma-algebra on the arm set, define its importance-weighted score and true reward by

$$
Y_h=K r_A\mathbf 1_{\{A=h(X)\}},\qquad R(h)=\mathbb E[r_{h(X)}].
$$

Here $\mathbf 1_E$ is the indicator of an event $E$. Then $0\le Y_h\le K$ and

$$
\mathbb E[Y_h\mid X,\mathbf r]=r_{h(X)},\qquad \mathbb E[Y_h^2\mid X,\mathbf r]=K r_{h(X)}^2.
$$

In particular, $\mathbb E[Y_h]=R(h)$ and $\mathbb E[Y_h^2]\le K R(h)\le K$.

For each arm $b$, the constant policy with value $b$ gives the estimate $Y_b=K r_A\mathbf 1_{\{A=b\}}$ of the reward of that arm, and $\mathbb E[Y_b\mid X]=\mathbb E[r_b\mid X]$ almost surely.

**Proof.** Given $(X,\mathbf r)$, only the draw $A=h(X)$ contributes to either moment, and it has probability $1/K$. Averaging the identities and using $u^2\le u$ for $u\in[0,1]$ gives the unconditional bounds. Taking a constant policy and conditioning again on $X$ gives the arm-wise unbiasedness identity.

## Depends on

- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Sources

- J. Langford and T. Zhang, *The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*, NeurIPS 2007, Section 2, Equation (1) and Lemma 2.1 (PDF p. 3); Section 4.1 uses the second-moment bound (PDF p. 6). [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf)
