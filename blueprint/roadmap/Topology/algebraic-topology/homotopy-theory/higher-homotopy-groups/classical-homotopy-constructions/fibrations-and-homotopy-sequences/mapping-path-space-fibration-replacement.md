# Mapping-path replacement by a fibration

For a continuous map f:X→B define E_f={(x,γ)∈X×B^I:γ(0)=f(x)} and p(x,γ)=γ(1). With the compact-open topology on B^I, p:E_f→B is a Hurewicz fibration. The map $j(x)=(x,const_{f(x)})$ is a homotopy equivalence with inverse the X-projection and p∘j=f. The image of p is the union of path components of B meeting f(X); in particular p is surjective if X is nonempty and B is path-connected.

## Proof sketch

Contract γ to its initial point by reparametrizing γ((1-t)s); this retracts E_f onto j(X). For lifting, concatenate the initial γ with the base homotopy traced up to time t. The compact-open exponential law proves continuity. Path lifting gives the surjectivity assertion exactly on the components specified.

## Depends on

- [Hurewicz fibrations](hurewicz-fibration.md)
- [Path Object](../../../../../categorical-topology/compact-open-homotopy-pullbacks/path-object.md)
- [Path Eval Zero](../../../../../categorical-topology/compact-open-homotopy-pullbacks/path-eval-zero.md)
- [Path Eval One](../../../../../categorical-topology/compact-open-homotopy-pullbacks/path-eval-one.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Proposition 4.64 and following deformation retraction, pp. 407–408.
- J. Peter May, A Concise Course in Algebraic Topology, University of Chicago Press, 1999 — [source edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 7, §3, pp. 50–51.
