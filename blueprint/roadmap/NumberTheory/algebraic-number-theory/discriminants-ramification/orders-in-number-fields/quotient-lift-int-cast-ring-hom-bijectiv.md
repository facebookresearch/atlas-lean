# $\mathbb{Z}/f\mathbb{Z} \cong (\mathbb{Z} + f\mathcal{O}_K)/\mathfrak{c}$

Let
$K \neq \mathbb{Q}$ be a number field ($[K : \mathbb{Q}] \geq 2$) with ring of integers
$\mathcal{O}_K$, let $f$ be a positive integer, let $O = \mathbb{Z} + f\mathcal{O}_K$
(`NumberField.orderOfConductor`) and let $\mathfrak{c} = f\mathcal{O}_K$ be its conductor
(`NumberField.conductorIdeal_orderOfConductor`), viewed as an ideal of $O$ (its preimage under
$O \hookrightarrow \mathcal{O}_K$). Then the ring homomorphism
$\mathbb{Z}/f\mathbb{Z} \to O/\mathfrak{c}$ induced by $\mathbb{Z} \to O$ is bijective, that is,
a ring isomorphism.

K. Conrad, *The conductor ideal of an order*, Remark 2.3 (p. 3), for $a = c\mathcal{O}_K$ with
$c \geq 2$: "Since $a \cap \mathbb{Z} = c\mathcal{O}_K \cap \mathbb{Z} = c\mathbb{Z}$,
$O/a = (\mathbb{Z} + a)/a \cong \mathbb{Z}/c\mathbb{Z}$ as rings"; here also $f = 1$ is allowed
(both rings are then zero).
