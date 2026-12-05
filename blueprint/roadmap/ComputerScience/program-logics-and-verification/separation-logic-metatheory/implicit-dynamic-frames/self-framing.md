# Semantic self-framing of a heap assertion

Let $A(H,\Pi,\sigma)$ express satisfaction in a total heap, permission mask and environment. Write $H'\equiv_\Pi H$ for agreement on all positively permitted cells. Then $A$ is **self-framing** when

$$
\forall H,\Pi,\sigma,H'.\quad
 A(H,\Pi,\sigma)\land H'\equiv_\Pi H\ \Rightarrow\ A(H',\Pi,\sigma).
$$

The mask in the agreement test is the very mask in which $A$ holds, not a separately chosen footprint. Heap agreement is symmetric, so fixed-mask truth cannot depend on unpermitted cell values. For a cell that may take two different integer values, a field equality alone need not be self-framing: take the mask to be zero.

## Depends on

- [Total heaps, permission masks and restriction](permission-masks.md)

## Proof depends on

Definition only.

## Sources

- Matthew J. Parkinson and Alexander J. Summers, [*The Relationship Between Separation Logic and Implicit Dynamic Frames*](https://pm.inf.ethz.ch/publications/ParkinsonSummers11.pdf), ECOOP 2011, Definition 10 and the following field-equality example.
