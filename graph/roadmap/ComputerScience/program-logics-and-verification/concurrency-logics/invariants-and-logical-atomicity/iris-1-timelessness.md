# Timelessness in Iris 1.0

In Iris 1.0, $\mathrm{timeless}(P)$ is an assertion saying that $P$ is not affected by the later modality; physical state assertions and ghost assertions are examples (POPL, §4, p. 7). The POPL paper leaves its formal definition to a technical appendix. Jung et al. later recall that Iris 1.0 and 2.0 defined timelessness semantically, in the model of the logic (JFP, §5.7, p. 41). In the model of Iris 3.1 they state the semantic criterion as follows: $P$ is timeless if, for every resource $a$ and every natural step index $n$ at which $a$ is valid, truth of $P$ at $a$ at index zero implies truth at $a$ at index $n$. This condition includes $n=0$ and makes no demand at an invalid index.

In the Iris 1.0 calculus, $\mathrm{timeless}(P)$ occurs as a premise of VSTIMELESS. With the view shift written without a mask as in Figure 9, this rule is

$$
\frac{\mathrm{timeless}(P)}{\triangleright P\Rrightarrow P}.
$$

This is a rule for using the condition, not a definition by equivalence. In the atomic shift of Figure 13 it is the client's precondition that must be timeless.

## Depends on

- [Assertions in Iris 1.0](iris-1-assertions.md)
- [Masked view shifts in Iris 1.0](iris-1-masked-view-shifts.md)

## Proof depends on

None.

## Expansion

Give the interpretation of the assertion $\mathrm{timeless}(P)$ at a particular world and step index and connect it to VSTIMELESS. The criterion above, stated in the Iris 3.1 model, does not specify that interpretation in the Iris 1.0 model. Section 4 of the POPL paper refers the formal definition to an appendix. The internal definition in [Except-0 modality and timeless propositions](../iris-base-logic/except-0-modality-and-timeless-propositions.md) belongs to Iris 3.x (JFP, §5.7, pp. 41-42).

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §4, pp. 7-8, Figure 9 and the discussion of timeless propositions (VSTIMELESS, examples and the reference to the appendix), and §7.1, pp. 10-11, Figure 13 (condition on the precondition).
- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: A modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §5.7, pp. 41-42 (semantic criterion at valid indices in the Iris 3.1 model, its use in Iris 1.0 and 2.0, and the Iris 3.x definition in the logic).
