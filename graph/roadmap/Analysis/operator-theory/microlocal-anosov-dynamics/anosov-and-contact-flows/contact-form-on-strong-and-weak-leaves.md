# Restrictions of the contact form and its derivative to Anosov leaves

Let $\varphi_t$ be a smooth contact Anosov flow on a closed connected manifold $M$ of dimension $2m+1$, $m\ge1$, with contact form $\alpha$ and Reeb generator $X$. For the immersions $i_j:W^j(x)\to M$ of the strong stable, strong unstable, weak stable and weak unstable leaves through any $x\in M$, respectively, one has

$$
i_s^*\alpha=0,\qquad i_u^*\alpha=0,\qquad i_{ws}^*(d\alpha)=0,\qquad i_{wu}^*(d\alpha)=0.
$$

The last two vanishings concern pairs of vectors tangent to the same weak leaf, not a stable vector paired with an unstable one.

## Depends on

- [Contact Anosov flow](contact-anosov-flow.md): the Reeb generator $X$ satisfies $d\alpha(X,\cdot)=0$.
- [Strong and weak foliations of an Anosov flow](strong-and-weak-foliations-of-an-anosov-flow.md): the strong tangent spaces are $E_s$ and $E_u$; the corresponding weak spaces add the direction $\mathbb R X$.

## Proof depends on

- [Preservation of the contact form and its derivative](geodesic-vector-field-is-reeb-field.md): clause 2 applies to any contact Anosov flow on a closed manifold and gives $\varphi_t^*\alpha=\alpha$ and $\varphi_t^*(d\alpha)=d\alpha$.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the continuous pointwise norms of the two forms are bounded on the compact manifold.
- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md): for $t\ge0$, $d\varphi_t$ contracts stable vectors exponentially and $d\varphi_{-t}$ contracts unstable vectors exponentially.

## Sources

- C. Liverani, [*On contact Anosov flows*](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n3-p06.pdf), Ann. of Math. (2) 159 (2004), no. 3, 1275–1312, Appendix B, p. 1301, first paragraph and Lemma B.2 with its proof.
