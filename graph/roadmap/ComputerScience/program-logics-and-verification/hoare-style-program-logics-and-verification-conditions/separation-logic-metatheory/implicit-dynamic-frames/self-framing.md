# Semantic self-framing of a heap assertion

Let $A$ be an assertion interpreted in [total heaps and permission masks](permission-masks.md), and write $(H,\Pi,\sigma)\models A$ when it holds in the total heap $H$, mask $\Pi$ and environment $\sigma$. Write $H'\equiv_\Pi H$ for agreement on all positively permitted cells. Then $A$ is **self-framing** when

$$
\forall H,\Pi,\sigma,H'.\quad
 (H,\Pi,\sigma)\models A\ \land\ H'\equiv_\Pi H\ \Rightarrow\ (H',\Pi,\sigma)\models A.
$$

The mask in the agreement test is the very mask in which $A$ holds, not a separately chosen footprint. Heap agreement is symmetric, so for a self-framing $A$ and $H'\equiv_\Pi H$ the assertion holds in $(H,\Pi,\sigma)$ exactly when it holds in $(H',\Pi,\sigma)$: its truth at a fixed mask does not depend on the values of cells with permission zero.

A field equality alone is not self-framing. The equality $x.f=5$ holds in $(H,\Pi,\sigma)$ when $H(\sigma(x),f)=5$, whatever the mask. With $\sigma(x)=\iota$, $H(\iota,f)=5$ and the mask that is zero everywhere, it holds; the heap $H'$ that agrees with $H$ except that $H'(\iota,f)=4$ agrees with $H$ on that mask, and $x.f=5$ fails in $(H',\Pi,\sigma)$.

## Depends on

- [Total heaps, permission masks and restriction](permission-masks.md)

## Proof depends on

Definition only.

## Sources

- Matthew J. Parkinson and Alexander J. Summers, [*The Relationship Between Separation Logic and Implicit Dynamic Frames*](https://pm.inf.ethz.ch/publications/ParkinsonSummers11.pdf), ECOOP 2011, Definition 6 (evaluation of $x.f$ in the total heap), Definition 8 (agreement) and Definition 10 (framing and self-framing), with the field-equality example after Definition 10.
