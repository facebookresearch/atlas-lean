# Bernoulli partitions with prescribed distribution

Let $G$ be a countably infinite [group](../../../GroupTheory/group-basics/group.md) and let $G\curvearrowright(X,\mu)$ be an aperiodic ergodic probability-measure-preserving [action](../../../GroupTheory/permutation-groups/group-actions/group-action.md) on a [probability space](../../../Probability/foundations/probability-measures/is-probability-measure.md) $(X,\mu)$.

Let $\Sigma$ be a $G$-invariant sub-$\sigma$-algebra and let $\bar p$ be a probability vector. Write $\mathrm H(\bar p)$ for its [Shannon entropy](shannon-entropy-of-a-base-space.md) and $h_G(X,\mu\mid\Sigma)$ for the action's Rokhlin entropy relative to $\Sigma$.

If

$$
\mathrm H(\bar p)\leq h_G(X,\mu\mid\Sigma),
$$

then there is a partition $\alpha$ with $\operatorname{dist}(\alpha)=\bar p$ which is $G$-Bernoulli over $\Sigma$, where $\operatorname{dist}(\alpha)$ is the vector of the $\mu$-measures of the atoms of $\alpha$.

## Expansion

- Define aperiodic and ergodic probability-measure-preserving actions, class-bijective sub-$\sigma$-algebras and the Rokhlin entropy relative to a $G$-invariant sub-$\sigma$-algebra (Seward, §2).
- Define a partition that is $G$-Bernoulli, or weakly $G$-Bernoulli, over a $G$-invariant sub-$\sigma$-algebra (Seward, Definitions 3.2 and 3.4).
- Define the full group $[E^X_G]$ and its $\mathcal F$-expressible elements (Seward, §4 and Definition 4.1), and the external past $\mathcal P_\xi$ (Seward, Definition 8.1).
- Define the Kolmogorov–Sinai entropy of a partition relative to an invariant sub-$\sigma$-algebra for an aperiodic transformation (Seward, §5).
- Prove that for an aperiodic Borel action and $\epsilon>0$ there is a countably generated class-bijective $G$-invariant sub-$\sigma$-algebra $\Omega$ with $h_{G,\mu}(\Omega)<\epsilon$ for every invariant probability measure $\mu$, so that $\mathcal F=\Sigma\vee\Omega$ is class-bijective and $h_{G,\mu}(\xi\mid\Sigma)-\epsilon\leq h_{G,\mu}(\xi\mid\mathcal F)\leq h_{G,\mu}(\xi\mid\Sigma)$ (Seward, Lemma 2.2).
- Prove that an $\mathcal F$-expressible $T\in[E^X_G]$ satisfies $T(A)\in\sigma\text{-alg}_G(A)\vee\mathcal F$ for every Borel set $A$ (Seward, Lemma 4.2).
- Prove that for an ergodic action and an aperiodic $\mathcal F$-expressible $T\in[E^X_G]$, $h_G(\alpha\mid\mathcal F)\leq h^{\mathrm{KS}}_T(\alpha\mid\mathcal F)$ for every partition $\alpha$ (Seward, Lemma 4.5).
- Prove that for an aperiodic action, a class-bijective $\mathcal F$ and an aperiodic $\mathcal F$-expressible $S\in[E^X_G]$, a partition $\beta$ that is weakly $G$-Bernoulli over $\mathcal F$ is weakly $S$-Bernoulli over $\mathcal F$; $S$-ergodicity of $\mu\restriction\mathcal F$ passes to $\mu\restriction\sigma\text{-alg}_S(\beta)\vee\mathcal F$; if $\beta$ is $G$-Bernoulli over $\mathcal F$ it is $S$-Bernoulli over $\mathcal F$; and a partition contained in $\sigma\text{-alg}_S(\beta)\vee\mathcal F$ that is $S$-Bernoulli over $\mathcal F$ is $G$-Bernoulli over $\mathcal F$ (Seward, Lemma 4.6).
- Prove that for an aperiodic Borel action and a countably generated class-bijective $\mathcal F$ there is an $\mathcal F$-expressible $S\in[E^X_G]$ such that $\nu\restriction\mathcal F$ is $S$-ergodic for every ergodic invariant probability measure $\nu$ (Seward, Lemma 4.7).
- Prove that for an aperiodic ergodic probability-measure-preserving $\mathbb Z$-action, an invariant sub-$\sigma$-algebra $\mathcal F$ and a probability vector $\bar p$ with $\mathrm H(\bar p)\leq h^{\mathrm{KS}}_{\mathbb Z}(X,\mu\mid\mathcal F)$ there is a partition with distribution $\bar p$ that is $\mathbb Z$-Bernoulli over $\mathcal F$, (Seward, Lemma 5.1).
- Prove that for an aperiodic Borel $\mathbb Z$-action, a countably generated invariant $\mathcal F$, a Borel family $\Omega$ of invariant probability measures with an invariant Borel selection $m:X\to\Omega$, and a countable Borel partition $\xi$ with $h^{\mathrm{KS}}_{\mathbb Z,\omega}(\xi\mid\mathcal F)<\infty$ for all $\omega\in\Omega$, there is a Borel partition $\alpha$ that, for every $\omega$, is weakly $(\mathbb Z,\omega)$-Bernoulli over $\mathcal I_{\mathbb Z}$, has $\sigma\text{-alg}_{\mathbb Z}(\alpha)$ $\omega$-independent of $\mathcal F$ relative to $\mathcal I_{\mathbb Z}$ and satisfies $\mathrm H_\omega(\alpha\mid\mathcal I_{\mathbb Z})=h^{\mathrm{KS}}_{\mathbb Z,\omega}(\xi\mid\mathcal F)$ (Seward, Corollary 6.3).
- Prove that for an aperiodic Borel action and a countably generated class-bijective $\mathcal F$ there are an aperiodic $\mathcal F$-expressible $T\in[E^X_G]$ and a $T$-invariant $\mathcal F$-[measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f:X\to[0,1]$ such that two points lie in the same $T$-orbit if and only if they lie in the same $G$-[orbit](../../../GroupTheory/permutation-groups/group-actions/orbit.md) and have equal $f$-values (Seward, Corollary 7.4).
- Prove that the external past $\mathcal P_\xi$ is countably generated when $\mathcal F$ is, is $T$-invariant, satisfies $\sigma\text{-alg}_T(\xi)\vee\mathcal P_\xi\subseteq\mathcal F\vee\sigma\text{-alg}_G(\xi)$, and that its restriction to $f^{-1}([0,t))$ lies in $\mathcal F\vee\sigma\text{-alg}_G(\xi_{[0,t)})$ for every $t$ (Seward, Lemma 8.2).
- Prove that a partition that is $G$-Bernoulli over $\mathcal F$ is $T$-Bernoulli over its external past, and that, when $\mathcal I_T\subseteq\mathcal F$, a partition $\beta\subseteq\sigma\text{-alg}_T(\xi)\vee\mathcal P_\xi$ that is weakly $T$-Bernoulli over $\mathcal I_T$ with $\sigma\text{-alg}_T(\beta)$ independent of $\mathcal P_\xi$ relative to $\mathcal I_T$ is weakly $G$-Bernoulli over $\mathcal F$ (Seward, Lemma 8.4).
- Prove that $h_G(\xi\mid\mathcal F)\leq h^{\mathrm{KS}}_T(\xi\mid\mathcal P_\xi)$ for every countable partition $\xi$ with $\mathrm H(\xi\mid\mathcal F)<\infty$ (Seward, Lemma 8.5).
- Prove the inverse-limit formula for Rokhlin entropy: for an increasing sequence of partitions $\xi_n$ generating the Borel $\sigma$-algebra, $\lim_n h_G(\xi_n\mid\Sigma)=h_G(X,\mu\mid\Sigma)$ (Seward, proof of Theorem 9.1, citing Alpeev and Seward, Theorem 6.3).

## Depends on

- [Shannon entropy of a base space](shannon-entropy-of-a-base-space.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Orbit of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/orbit.md)

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101; [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), §9, Theorem 9.1 and its proof, arXiv PDF pp. 31–35; §2, arXiv PDF pp. 8–9; Definitions 3.2 and 3.4, arXiv PDF pp. 10–11; Definition 4.1; Definition 8.1.
- A. Alpeev and B. Seward, *Krieger's finite generator theorem for ergodic actions of countable groups III*, preprint, [arXiv:1705.09707](https://arxiv.org/abs/1705.09707), Theorem 6.3.
