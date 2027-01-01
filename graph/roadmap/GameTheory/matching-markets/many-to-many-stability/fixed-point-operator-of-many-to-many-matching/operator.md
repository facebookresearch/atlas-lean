# The update operator on pre-matchings

In a [finite many-to-many market](../many-to-many-matching/definitions/market.md) with preferences $P$, let equality be decidable on both the worker set $W$ and the firm set $F$. Either set may be empty. The operator $T$ sends a [pre-matching](pre-matching.md) $\nu$ to the pre-matching defined by

$$
(T\nu)(f)=\mathrm{Ch}(U(f,\nu),P(f))\quad(f\in F),\qquad
(T\nu)(w)=\mathrm{Ch}(V(w,\nu),P(w))\quad(w\in W).
$$

Each firm [chooses its most preferred subset](../many-to-many-matching/definitions/choice.md) of the [workers willing to add it](willing-workers.md), $U(f,\nu)$. Each worker does the same for the [firms willing to hire them](willing-firms.md), $V(w,\nu)$. Both choices use the original assignments in $\nu$.

## Related topics

- [Pre-matchings and Adachi's operator](../../../../GraphTheory/matchings-and-flows/stable-matching-structure-and-polytopes/adachi-pre-matching-operator.md): the one-to-one version.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1.
