# Lifting a π-reduction through type erasure

Let $A$ be an annotated π-term over a nonempty finite label set $L$.
Traverse $A$ through parallel composition and restriction only. Let $k(A)$
count the restrictions visited this way, the active restrictions, including
unused binders. At each whole choice $M$ or replication $!M$ where the
traversal stops, count all restriction occurrences in $M$, including those
inside guarded continuations and nested replications. Let $m(A)$ be the maximum
of these counts, or zero when there are no such components. Use the same
counts for plain terms. Both counts refer to the given syntax.

For every plain reduction $\operatorname{erase}(A)\to Q$ there is an
annotated reduction $A\to B$ with

$$
\operatorname{erase}(B)\equiv Q,\qquad
k(B)\le k(A)+2m(A),\qquad m(B)\le m(A),
$$

where $\equiv$ is structural congruence. One can retain all the old active
restrictions with their labels. Only the active restrictions of the fired
continuations need new labels. All other labels on retained occurrences
are unchanged.

If the active labels of $A$ are pairwise distinct and
$k(A)+2m(A)\le |L|$, the active labels of $B$ can also be chosen pairwise
distinct. No distinctness or capacity assumption is needed for the lift
itself.

## Depends on

- [Plain π-terms](term.md)
- [Annotated π-terms](proc.md)
- [Guarded choices](choice.md)
- [Prefixes](prefix.md)
- [Type erasure](erase.md)
- [Structural congruence](cong.md)
- [Reduction](reduces.md)
- [Re-annotation of active restrictions](reannot.md)

## Proof depends on

- [Finite branching of plain π-reduction modulo structural congruence](finite-branching-of-plain-pi-reduction.md)
- [Branch selection](offers.md)
- [Substitution](subst.md)
- [Lifting free variables](lift.md)
- [Swapping variables](swap.md)

## Expansion

Check the lift from an arbitrary annotation, including differently labeled
copies that agree after erasure. Verify that the selected step preserves
surviving labels and that substitution and copying guarded choices respect
both bounds. The target erasure is required only up to congruence.

## Sources

See the [reduction and annotation conventions](hierarchy-from-termination.md#sources).
The lifting result and its bounds are derived here.
