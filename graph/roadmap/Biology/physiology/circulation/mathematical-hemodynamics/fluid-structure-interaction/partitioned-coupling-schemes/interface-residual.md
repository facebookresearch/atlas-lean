# Interface residual for implicit fluid–structure coupling

Fix one time step and the state at its start. Write $D$ for the real vector space of interface displacement variables and $L$ for the interface loads. Take the two time-step operators as given on the inputs used:

- The fluid operator $\mathcal F$ takes a proposed interface displacement $x$ to the force $\mathcal F(x)$ in $L$ exerted on the structure.
- The structure operator $\mathcal S$ takes that load to the interface displacement $\mathcal S(\mathcal F(x))$ in $D$ returned by the structure solve.

The **interface residual** is the proposed displacement minus the returned displacement:

$$
R(x)=x-\mathcal S(\mathcal F(x)).
$$

The implicit interface equation at the end of the step is $x=\mathcal S(\mathcal F(x))$, written as $R(x)=0$.

## Depends on

- [Module over a semiring](../../../../../../Algebra/modules/module.md), over the real numbers, for subtraction in the displacement space.

## Proof depends on

None; this is a definition.

## Sources

- Jean-Frédéric Gerbeau and Marina Vidrascu, [*A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in blood flows*](https://www.numdam.org/item/10.1051/m2an:2003049.pdf), *ESAIM: Mathematical Modelling and Numerical Analysis* **37** (4), 2003, 631–647, §4.1, p. 637, (19)–(21), and §4.3, p. 638, definition of $R$.
