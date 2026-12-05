# Beth's definability theorem

Let $L$ be a first-order language with equality, $T$ a set of $L$-sentences and $R$ an $n$-ary relation symbol of $L$. Suppose $T$ **implicitly defines** $R$: whenever $M,N$ are first-order models of $T$ with nonempty carriers and a bijection between their carriers is an isomorphism after forgetting $R$, that bijection also preserves and reflects $R$. The hypothesis ranges over all models of the theory, not a fixed structure or a class with a prescribed upper size bound.

Then there is a single $L$-formula $\theta(x_1,\ldots,x_n)$ whose [vocabulary](../first-order-logic/first-order-syntax/formula-symbols.md) omits $R$ and whose free variables are among the indicated variables, such that for every model $M$ of $T$ with nonempty carrier and tuple $\bar a$ in its carrier,

$$
R^M(\bar a)\quad\Longleftrightarrow\quad M\models\theta[\bar a].
$$

This is **explicit definability** over $T$. The same formula must work in every model. The displayed equivalence relates two truth judgments; it is not an assertion that $R$ and a formula are identical syntactic objects.

## Depends on

- [Symbols of a formula](../first-order-logic/first-order-syntax/formula-symbols.md)

## Proof depends on

- [Craig interpolation for first-order logic](../proof-theory/craig-interpolation-for-first-order-logic.md)
- [Compactness theorem for first-order logic](compactness-theorem-for-first-order-logic.md)

## Expansion

Rename $R$ in a second copy of $T$ but keep the other symbols fixed. Implicit definability rules out a joint model of these theories in which the two predicates disagree on a tuple. Compactness reduces the inconsistency to finite premises. Craig interpolation gives a formula using only the shared vocabulary, so neither copy of $R$ is needed in the definition. Conversely, an isomorphism of the reducts preserves satisfaction of every $R$-free formula, explaining why an explicit definition also gives implicit definability.

## Sources

- S. R. Buss, [*An Introduction to Proof Theory*](https://www.math.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf), in *Handbook of Proof Theory* (1998), Chapter I, §2.5.6, p. 58: implicit and explicit definability, Beth’s theorem and its proof via Craig interpolation. See also §2.5.5 for interpolation.
- E. W. Beth, “On Padoa’s method in the theory of definition,” *Indagationes Mathematicae* 15 (1953), 330–339.
