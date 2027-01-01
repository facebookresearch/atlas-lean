# Timelessness in Iris 1.0

In Iris 1.0, $\mathrm{timeless}(P)$ is itself an assertion, defined in the model of the logic (technical appendix, §4.2, p. 9). In that model an assertion $p$ sends each world $W$ to a set $p(W)$ of pairs $(n,r)$ of a step index $n\in\mathbb{N}$ and a resource $r$. The assertion $\mathrm{timeless}(p)$ holds at world $W$ for $(n,r)$ when, for every world $W'\ge W$, every resource $r'$ and every $k$ with $0<k\le n$, truth of $p$ at $(k-1,r')$ in $W'$ implies truth of $p$ at $(k,r')$ in $W'$:

$$
\mathrm{timeless}(p)\triangleq\lambda W.\,\bigl\{(n,r)\bigm|\forall W'\ge W.\ \forall k\le n.\ \forall r'.\ k>0\land(k-1,r')\in p(W')\Rightarrow(k,r')\in p(W')\bigr\}.
$$

The condition does not involve $r$, and at $n=0$ it holds vacuously. The appendix shows that this defines an assertion and that $\mathrm{timeless}$ is non-expansive (Lemma 8, p. 9), and it glosses $\mathrm{timeless}(P)$ as $P$ not depending on the step index (§6.2, p. 12). Physical state assertions and ghost assertions are examples (POPL, §4, p. 7).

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

The definition above is read in the Iris 1.0 model: the worlds and their order, the resources, and the interpretation of assertions as world-indexed sets of step-indexed resources. Those model prerequisites are the items on the Expansion of [Assertions in Iris 1.0](iris-1-assertions.md); once they have pages, link them here and connect the definition to VSTIMELESS.

## Remarks

The source's claims beyond the statement above. Jung et al. later recall that Iris 1.0 and 2.0 defined timelessness semantically, in the model of the logic (JFP, §5.7, p. 41). In the model of Iris 3.1 they state a different semantic criterion: $P$ is timeless if, for every resource $a$ and every natural step index $n$ at which $a$ is valid, truth of $P$ at $a$ at index zero implies truth at $a$ at index $n$ (JFP, §5.7, p. 41). The internal definition in [Except-0 modality and timeless propositions](../iris-base-logic/except-0-modality-and-timeless-propositions.md) belongs to Iris 3.x (JFP, §5.7, pp. 41-42).

## Sources

- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning (Technical Appendix)*](https://plv.mpi-sws.org/iris/appendix.pdf), 2 February 2015, §4.2, p. 9 (definition of timeless and Lemma 8), and §6.2, p. 12 (VSTIMELESS and the gloss on timelessness).
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and D. Dreyer, [*Iris: Monoids and Invariants as an Orthogonal Basis for Concurrent Reasoning*](https://iris-project.org/pdfs/2015-popl-iris1-final.pdf), POPL 2015, authors’ copy, §4, pp. 7-8, Figure 9 and the discussion of timeless propositions (VSTIMELESS and examples), and §7.1, pp. 10-11, Figure 13 (condition on the precondition).
- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer, [*Iris from the ground up: A modular foundation for higher-order concurrent separation logic*](https://people.mpi-sws.org/~dreyer/papers/iris-ground-up/paper.pdf), *Journal of Functional Programming* 28, e20 (2018), §5.7, pp. 41-42 (the Remark: semantic criterion at valid indices in the Iris 3.1 model, its use in Iris 1.0 and 2.0, and the Iris 3.x definition in the logic).
