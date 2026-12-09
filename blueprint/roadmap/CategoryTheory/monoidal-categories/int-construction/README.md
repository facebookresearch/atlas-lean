# Int construction

In a traced symmetric monoidal category, a trace closes a feedback wire without first requiring that the feedback object have a dual. In the Int construction an object is a pair of a forward object and a backward object. A map from $(A^+, A^-)$ to $(B^+, B^-)$ is represented by a map $A^+ \otimes B^- \to B^+ \otimes A^-$ in the original category. To compose two such maps, connect the forward and backward wires at the intermediate pair; trace out the intermediate backward object. Swapping the two components gives the dual in the resulting compact closed category. Objects of the original category enter with the tensor unit as their backward component.

Read the construction first, including its trace-based composition and embedding. Then follow the tensor and the maps induced by traced functors. Last, read how a traced functor into a compact closed target extends along the embedding, with comparison isomorphisms: the target's duals let it interpret the backward components. These are reading links into the existing development, not new theorem statements or claims of formalization coverage.

- [The Int construction](the-int-construction/README.md)
- [Tensor structure and functoriality of Int](tensor-structure-and-functoriality-of-int/README.md)
- [Extending traced functors along Int](extending-traced-functors-along-int/README.md)

For the pair construction and compact-closed embedding, see A. Joyal, R. Street and D. Verity, *Traced monoidal categories*, Mathematical Proceedings of the Cambridge Philosophical Society 119 (1996), 447–468, [doi:10.1017/S0305004100074338](https://doi.org/10.1017/S0305004100074338), Propositions 4.1 and 5.1. Proposition 5.2 gives the source context for extension and comparison. This guide uses the symmetric specialization of the paper's balanced framework. The citation does not credit every implementation-specific lemma or claim a formalized bicategorical biadjunction.
