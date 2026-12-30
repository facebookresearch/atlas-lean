# Simple Lebesgue spectrum on the smooth three-torus, as a statement

On $M=(\mathbb R/\mathbb Z)^3$, let $m$ be the product of the normalized Haar probabilities, and write $H_0=\{g\in L^2(M,m;\mathbb C):\int g\,dm=0\}$. This is the statement that there is a bijection $T:M\to M$ preserving $m$, such that $T$ and $T^{-1}$ each have smooth local lifts through $\mathbb R^3\to M$ at every point of the cover, with the following properties. The map $T$ is ergodic. There is an $f\in H_0$ that is real almost everywhere, and its integer Koopman iterates $v_n=f\circ T^n$, interpreted as almost-everywhere equalities for each $n\in\mathbb Z$, form an orthonormal family with dense **complex** linear span in all of $H_0$. For the circle with normalized Haar measure there is a surjective complex linear isometry $W:H_0\to L^2(\mathbb R/\mathbb Z;\mathbb C)$ satisfying

$$ W(g\circ T)(z)=e^{2\pi i z}(Wg)(z) \quad\text{a.e. in }z,\qquad g\in H_0. $$

Here $g\circ T$ is the mean-zero $L^2$ class given by almost-everywhere composition with $T$.

As the OpenAI preprint cited below states (Section 1), this is the probability-preserving form of Banach's simple Lebesgue-spectrum problem, which differs from the real-line question that Ulam recorded and attributed to Banach; the preprint also recalls that Rokhlin asked for ergodic automorphisms with simple, or at least finite-multiplicity, Lebesgue spectrum. In a 2017 preprint, Ageev called the question whether there is a transformation with simple Lebesgue spectrum "the oldest unsolved problem, associated with Banach". A proof of the statement here has been claimed in an OpenAI preprint, "A smooth three-torus diffeomorphism with simple Lebesgue spectrum" (23 September 2026).

## Proof depends on

- [A simple Lebesgue spectrum has a real generating function](mixing/simple-lebesgue-spectrum-has-a-real-generating-function.md)

## Expansion

The conditions on $T$ are not independent. For a bijection $T$ that preserves $m$ and is measurable with its inverse, the isometry $W$ alone already gives the function $f$, which can be chosen real, and the ergodicity of $T$; conversely, $f$ gives $W$. This is the content of the page under Proof depends on. So what is left to break down is the existence of a smooth $T$ with a smooth inverse for which one of these two conditions holds.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ThreeTorus.simple_lebesgue_spectrum` in the challenge file [lean/ComparatorChallenges/ThreeTorus.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeTorus.lean#L21-L83), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeTorus.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/144.md)
- O. N. Ageev, *On multiple Lebesgue functions*, arXiv:1702.04230 (14 February 2017), <https://arxiv.org/abs/1702.04230>: Section 1. The source is a preprint.
- OpenAI, *A smooth three-torus diffeomorphism with simple Lebesgue spectrum* (23 September 2026, released in the openai/math repository), Theorem 1.1 and Section 1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-smooth-three-torus-diffeomorphism-with-simple-Lebesgue-spectrum-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
