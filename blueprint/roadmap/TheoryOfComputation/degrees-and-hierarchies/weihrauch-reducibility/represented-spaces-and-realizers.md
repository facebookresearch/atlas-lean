# Represented spaces, problems and realizers

Computable analysis computes on reals, functions and closed sets by computing on *names* for them, infinite sequences of natural numbers. A representation fixes which sequences name which points, and a problem is computable when some computable map on names solves it.

**Problems.** A *problem* is a partial multi-valued function $f :\subseteq X \rightrightarrows Y$, that is, a relation $f \subseteq X \times Y$ read from input to output; $f(x) = \{ y : (x, y) \in f\}$ and $\operatorname{dom}(f) = \{ x : f(x) \neq \emptyset \}$ is the set of instances. For problems $f, g :\subseteq X \rightrightarrows Y$, $f$ *solves* $g$, written $f \sqsubseteq g$, when $\operatorname{dom}(g) \subseteq \operatorname{dom}(f)$ and $f(x) \subseteq g(x)$ for all $x \in \operatorname{dom}(g)$. Composition $h \circ f$ is defined at $x$ exactly when $x \in \operatorname{dom}(f)$ and $f(x) \subseteq \operatorname{dom}(h)$.

**Represented spaces.** A *represented space* $(X, \delta_X)$ is a set $X$ with a surjective partial map $\delta_X :\subseteq \mathbb N^{\mathbb N} \to X$, its *representation*; if $\delta_X(p) = x$ then $p$ is a *name* of $x$. Two representations of one set are *equivalent* when the identity is computable in both directions in the sense below.

**Realizers.** Let $(X, \delta_X)$ and $(Y, \delta_Y)$ be represented spaces and $f :\subseteq X \rightrightarrows Y$ a problem. A partial function $F :\subseteq \mathbb N^{\mathbb N} \to \mathbb N^{\mathbb N}$ is a *realizer* of $f$, written $F \vdash f$, when $\delta_Y F \sqsubseteq f \delta_X$; explicitly, for every name $p$ with $\delta_X(p) \in \operatorname{dom}(f)$, $F(p)$ is defined, lies in $\operatorname{dom}(\delta_Y)$, and

$$
\delta_Y(F(p)) \in f(\delta_X(p)).
$$

The problem $f$ is *computable* (resp. *continuous*) if it has a computable (resp. continuous) realizer, where computability of partial maps on Baire space $\mathbb N^{\mathbb N}$ is defined by Turing machines reading and writing infinite sequences, and continuity refers to the product topology of the discrete topology on $\mathbb N$. Equivalent representations give the same computable and continuous problems.

**Standard spaces.** A *computable metric space* $(X, d, \alpha)$ is a separable metric space with a dense sequence $\alpha : \mathbb N \to X$ such that $d \circ (\alpha \times \alpha)$ is a computable double sequence of reals. Its *Cauchy representation* is

$$
\delta_X(p) = \lim_{n \to \infty} \alpha(p(n)), \qquad \operatorname{dom}(\delta_X) = \{ p : d(\alpha(p(i)), \alpha(p(j))) < 2^{-j} \text{ for all } i > j \}.
$$

With a standard numbering of $\mathbb Q$ this gives the usual representations of $\mathbb R$ and $[0,1]$. Products are represented through the pairing $\langle p, q \rangle(2n) = p(n)$, $\langle p, q \rangle(2n+1) = q(n)$. For represented $X, Y$, the set $\mathcal C(X, Y)$ of continuous functions is represented by $\delta_{\mathcal C(X,Y)}(p) = f$ if and only if $\Phi_p \vdash f$, where $\Phi$ is a fixed standard representation of continuous partial maps on Baire space. In particular $\mathcal C[0,1] = \mathcal C([0,1], \mathbb R)$ is a represented space.

## Depends on

None.

## Proof depends on

None.

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Section 1, the composition convention and Definition 1.4 (pp. 2–3); Definitions 2.1–2.4 and the remarks on equivalent representations (pp. 4–5); Definitions 2.5 and 2.6 with the pairing functions (pp. 5–6). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11); numbering and pages were checked in arXiv v4 only.
- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*, arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Definition 2.2 (realizer) and the paragraph after it (p. 9). Published in Bull. Symbolic Logic 17(1) (2011) 73–117, [doi:10.2178/bsl/1294186663](https://doi.org/10.2178/bsl/1294186663); numbering and pages were checked in arXiv v4 only.
