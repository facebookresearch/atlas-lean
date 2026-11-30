# Garden-of-Eden theorem for countable amenable groups

Let $G$ be a countable [amenable group](../../../../GroupTheory/geometric-group-theory/amenable-groups/is-amenable.md), let $A$ be a finite nonempty alphabet, and let $\tau:A^G\to A^G$ be a [cellular automaton](../group-foundations/cellular-automata-on-groups.md). Then

$$
\tau\text{ is surjective}\quad\Longleftrightarrow\quad
\tau\text{ is pre-injective}.
$$

Pre-injectivity means that $\tau(x)=\tau(y)$ and $x,y$ differing at only finitely many sites imply $x=y$. It is not injectivity on all configurations. No quiescent letter is required.

## Proof sketch

Choose a right Følner sequence using the countable Følner criterion. The image $X=\tau(A^G)$ is a nonempty subshift. Surjectivity gives $h_{\mathcal F}(X)=\log|A|$ by the full-shift count, and full image entropy implies pre-injectivity. Conversely, pre-injectivity gives full image entropy; if $X$ were proper, the proper-subshift entropy gap would contradict that equality.

This extends the [lattice Garden-of-Eden theorem](../garden-of-eden-theorem.md). The full-shift domain and amenability are substantive hypotheses; this statement does not assert the equivalence on arbitrary subshifts or arbitrary groups.

## Depends on

- [Amenable groups](../../../../GroupTheory/geometric-group-theory/amenable-groups/is-amenable.md)
- [Cellular automata on groups](../group-foundations/cellular-automata-on-groups.md)
- [Pre-injectivity](../group-foundations/pre-injectivity.md)

## Proof depends on

- [The countable Følner criterion](countable-folner-criterion.md)
- [The image is a subshift](../group-foundations/image-is-a-subshift.md)
- [Entropy of the full shift](entropy-of-full-shift.md)
- [Proper-subshift entropy gap](proper-subshift-entropy-gap.md)
- [Pre-injective images have full entropy](pre-injective-images-full-entropy.md)
- [Full-entropy images force pre-injectivity](full-entropy-images-pre-injective.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Theorem 5.18 and its proof. The survey attributes the amenable-group extension to T. Ceccherini-Silberstein, A. Machì and F. Scarabotti, *Amenable groups and cellular automata*, Annales de l'Institut Fourier 49(2) (1999), 673–685.
