# SCPAC learnability

A class of computable hypotheses is SCPAC learnable (strongly computably PAC learnable) when some total computable learner, together with a total computable sample-size function, agnostically PAC learns it. Requiring the sample complexity to be computable is what distinguishes it from CPAC learnability.

**Setting.** The domain is $\mathcal{X} = \mathbb{N}$ and the label set is $\mathcal{Y} = \{0, 1\}$. A hypothesis is a total computable function $h : \mathbb{N} \to \{0,1\}$; a hypothesis class $\mathcal{H}$ is a set of hypotheses. A sample is a finite sequence $S \in \bigcup_{n} (\mathcal{X} \times \mathcal{Y})^n$. For a probability distribution $\mathcal{D}$ on $\mathcal{X} \times \mathcal{Y}$ the risk of $h$ is

$$
L_{\mathcal{D}}(h) = \Pr_{(x,y) \sim \mathcal{D}}[h(x) \ne y].
$$

**Definition (Sterkenburg).** $\mathcal{H}$ is *SCPAC learnable* if one can find a total computable function $A$ from samples to $\mathcal{H}$ and a total computable function $m_{\mathcal{H}} : \mathbb{N}^2 \to \mathbb{N}$ such that for all $a, b \in \mathbb{N}$ (with $a, b \ge 1$), all $m \ge m_{\mathcal{H}}(a, b)$ and every distribution $\mathcal{D}$ on $\mathcal{X} \times \mathcal{Y}$,

$$
\Pr_{S \sim \mathcal{D}^m}\Bigl[L_{\mathcal{D}}(A(S)) > \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h) + \tfrac{1}{a}\Bigr] < \tfrac{1}{b}.
$$

(The source writes $\min$ for the infimum.) Dropping the requirement that $m_{\mathcal{H}}$ be computable (keeping only that $A$ is total computable and PAC learns $\mathcal{H}$ in the agnostic, proper sense) gives *CPAC learnability* in the sense of Agarwal, Ananthakrishnan, Ben-David, Lechner and Urner.

## Depends on

- [Learners and proper outputs for a general loss](../../agnostic-pac-learning-and-uniform-convergence/learners-and-proper-outputs.md)
- [Agnostic PAC learnability with one learner for all sample sizes](../../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)

## Proof depends on

None.

## Related topics

- [Characterization of proper SCPAC learnability](scpac-characterization.md)

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.1, Definition 1; §2.2, Definitions 5 and 6.
