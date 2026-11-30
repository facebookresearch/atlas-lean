# Cellular automata on groups: foundations

These pages set up cellular automata over an arbitrary countable group $G$, between subshifts over finite nonempty
alphabets, following Ceccherini-Silberstein and Coornaert. Configurations are maps $x \colon G \to A$, the group acts
on the left by $(gx)(h) = x(g^{-1}h)$, and a local rule computes the new state at $g$ from the values $x(gs)$ for
$s$ in a finite memory set. Subshifts may be empty unless a statement says otherwise. The lattice $\mathbb{Z}^d$
and the full shift are the special case treated in the [parent chapter](../README.md); statements presented there for
$\mathbb{Z}^d$, such as the [Curtis–Hedlund–Lyndon theorem on $\mathbb{Z}^d$](../curtis-hedlund-lyndon-theorem-on-z-d.md)
and the [Garden-of-Eden theorem](../garden-of-eden-theorem.md), have group forms or group prerequisites here.

The shift, cylinder and subshift prerequisites use the canonical Mathlib definitions; the left-action and finite-domain-pattern notation below is explained alongside them. The topology page is a reading guide to the existing product-topology and compactness results.

The pages read in order: configurations, patterns and their topology; subshifts; cellular automata and their
memory sets; the Curtis–Hedlund–Lyndon characterization and its consequences (composition, inverses, images);
Garden of Eden patterns as finite witnesses of non-surjectivity; and pre-injectivity with its pattern form.

- [Configurations and translation shifts](group-configurations.md)
- [Finite patterns and cylinders](finite-patterns-and-cylinders.md)
- [Topological background for configuration spaces](topology-of-group-configuration-spaces.md)
- [Subshifts over monoids and groups](subshifts-on-groups.md)
- [Every subshift is determined by its forbidden patterns](subshifts-and-forbidden-patterns.md)
- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)
- [Minimal memory set of a cellular automaton on the full shift](minimal-memory-set-on-the-full-shift.md)
- [Curtis–Hedlund–Lyndon theorem over countable groups](curtis-hedlund-lyndon-on-groups.md)
- [Composition of cellular automata over a group](compose-cellular-automata.md)
- [The inverse of a bijective cellular automaton over a group is a cellular automaton](bijective-cellular-automata-inverse.md)
- [The image of a cellular automaton is a subshift](image-is-a-subshift.md)
- [Garden of Eden configurations and patterns over a group](garden-of-eden-patterns.md)
- [Non-surjectivity has a finite Garden of Eden witness](finite-garden-of-eden-witnesses.md)
- [Pre-injective cellular automata over a group](pre-injectivity.md)
- [Mutually erasable patterns](mutually-erasable-patterns.md)
- [Pre-injectivity is the absence of distinct mutually erasable patterns](pre-injectivity-and-patterns.md)
- [The XOR cellular automaton is pre-injective but not injective](xor-pre-injective-not-injective.md)
