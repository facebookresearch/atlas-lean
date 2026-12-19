# Plotkin–Power: algebraic operations and generic effects

For a strong monad on a cartesian closed category, algebraic operations, families of maps that commute with strong Kleisli extension, correspond bijectively to generic effects, single Kleisli maps from the parameter object to the arity object.

**Theorem (Plotkin and Power, 2003).** Let $\mathcal{C}$ be a cartesian closed category and $(T, \eta, \mu, t)$ a strong monad on $\mathcal{C}$, with strength $t_{\Gamma, X} : \Gamma \times TX \to T(\Gamma \times X)$. For $f : \Gamma \times X \to TY$ write $f^{\sharp} = \mu_Y \circ Tf \circ t_{\Gamma, X} : \Gamma \times TX \to TY$ for its strong Kleisli extension. Fix objects $A$ (the arity) and $B$ (the parameter).

1. An *algebraic operation* of arity $A$ and parameter $B$ is a family of morphisms $\alpha_X : B \times (TX)^A \to TX$, one for each object $X$, such that for all objects $\Gamma, X, Y$ and every $f : \Gamma \times X \to TY$ the following two morphisms $\Gamma \times B \times (TX)^A \to TY$ are equal: $(\gamma, b, k) \mapsto f^{\sharp}(\gamma, \alpha_X(b, k))$ and $(\gamma, b, k) \mapsto \alpha_Y(b, \lambda a.\, f^{\sharp}(\gamma, k\, a))$, written in the internal language of $\mathcal{C}$.
2. A *generic effect* of arity $A$ and parameter $B$ is a morphism $g : B \to TA$.

Then $\alpha \mapsto g_\alpha$ with $g_\alpha(b) = \alpha_A(b, \lambda a.\, \eta_A(a))$, and $g \mapsto \alpha^g$ with $\alpha^g_X(b, k) = \mathrm{ev}^{\sharp}(k, g(b))$, where $\mathrm{ev} : (TX)^A \times A \to TX$ is evaluation, are mutually inverse bijections between algebraic operations and generic effects of arity $A$ and parameter $B$.

In the special case $\mathcal{C} = \mathbf{Set}$, $B = 1$ and $A = n$ finite, generic effects are the elements of $T(n)$. If moreover $T$ is finitary (it preserves filtered colimits), then $T$ is the monad of a Lawvere theory $\mathcal{L}_T$ whose $n$-ary operations are the elements of $T(n)$, so the algebraic operations of finite arity are exactly the operations of $\mathcal{L}_T$. This last clause needs finitarity: the full powerset monad, for example, is not finitary.

## Expansion

The bijection is a direct calculation. From $\alpha$ to $g_\alpha$ and back: taking $\Gamma = (TX)^A$, $f = \mathrm{ev}$ and the identity continuation $\eta_A$ in the algebraicity equation gives $\mathrm{ev}^{\sharp}(k, \alpha_A(b, \eta_A)) = \alpha_X(b, \lambda a.\, \mathrm{ev}^{\sharp}(k, \eta_A(a))) = \alpha_X(b, k)$, using the unit law $f^{\sharp}(\gamma, \eta(x)) = f(\gamma, x)$. From $g$ to $\alpha^g$ and back: $g_{\alpha^g}(b) = \eta_A^{\sharp}(g(b)) = g(b)$ by the right unit law. That $\alpha^g$ is algebraic follows from the associativity of strong Kleisli extension and the naturality of the strength. The parameterization by $\Gamma$ is what makes the first calculation go through, since it lets the continuation $k$ itself be passed as the context.

The Lawvere-theory clause is the separate classical correspondence between finitary monads on $\mathbf{Set}$ and Lawvere theories, with $\mathcal{L}_T(n, m) = \mathbf{Set}(m, T n)$ as the opposite of the full subcategory of the Kleisli category on finite sets. Plotkin and Power treat enriched versions of both results, with countable arities and locally presentable bases; those need their own hypotheses and are not part of the statement above.

Key unstated prerequisites needed before this node is ready for formalization:

- Strong monads on a cartesian closed category, strong Kleisli extension and its unit and associativity laws.
- The internal-language reading of morphisms out of products and exponentials, used to state the algebraicity equation.
- Finitary monads on $\mathbf{Set}$ and their correspondence with Lawvere theories, for the last clause.

## Depends on

- [Strong monads](strong-monads.md)
- [Kleisli triples correspond to monads](kleisli-triples-correspond-to-monads.md)

## Proof depends on

- [Strong monads](strong-monads.md)
- [Kleisli triples correspond to monads](kleisli-triples-correspond-to-monads.md)

## Sources

- G. Plotkin and J. Power, "Algebraic operations and generic effects", *Applied Categorical Structures* 11(1) (2003), 69–94, [https://doi.org/10.1023/A:1023064908962](https://doi.org/10.1023/A:1023064908962) (the definitions of algebraic operation and generic effect for a strong monad and their correspondence; the finitary Lawvere-theory presentation of standard effects).
