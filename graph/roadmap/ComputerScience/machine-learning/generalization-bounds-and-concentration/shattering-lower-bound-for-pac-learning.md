# Shattering lower bound for PAC learning

Let $m \ge 1$. If a class $\mathcal{H}$ of binary classifiers shatters a set of size $2m$, then no learning
algorithm that uses $m$ examples is a $(1/8, 1/7)$-PAC learner for $\mathcal{H}$ in the realizable setting:
for every such algorithm there is a distribution realizable by $\mathcal{H}$ on which, with probability at
least $1/7$, its output has error at least $1/8$. In particular, a class of infinite VC dimension is not
PAC learnable.

## Depends on

- [Shattering by a range space](../../computational-geometry/epsilon-nets-and-epsilon-samples/set-shatters-concept-class-iff.md)
- [VC dimension as an extended supremum](../../computational-geometry/epsilon-nets-and-epsilon-samples/vc-dim-eq-i-sup-card.md)

## Expansion

- Prove the No-Free-Lunch theorem in the following form: for every learning algorithm $A$ that receives $m$ examples from $C\times\{0,1\}$, where $C$ is a set of size $2m$, some function $f:C\to\{0,1\}$ and the distribution $\mathcal D$ uniform on the pairs $(x,f(x))$, $x\in C$, satisfy $L_\mathcal{D}(f)=0$ and $\mathbb E_{S\sim\mathcal D^m}[L_\mathcal{D}(A(S))]\ge 1/4$ (Shalev-Shwartz and Ben-David, 2014, Section 5.1, proof of Theorem 5.1, pp. 61–63).
- Prove that a random variable with values in $[0,1]$ and expectation at least $1/4$ is at least $1/8$ with probability at least $1/7$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, Section 5.1, proof of Theorem 5.1, p. 62, left as Exercise 1).
- Prove that when $\mathcal H$ shatters $C$, every $f:C\to\{0,1\}$ is the restriction to $C$ of some $h\in\mathcal H$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, Section 6.2, paragraph before Corollary 6.4, p. 69).
- Prove that the distribution of the first step is then realizable by $\mathcal H$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, Section 6.2, paragraph before Corollary 6.4, p. 69).
- Prove that a class of infinite VC dimension shatters a set of size $2m$ for every $m\ge1$ (Shalev-Shwartz and Ben-David, 2014, Section 6.2, proof of Theorem 6.6, p. 70).

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Corollary 6.4. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
