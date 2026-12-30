# Hedonic equilibria and optimal transport

Competitive markets in which buyers and sellers of many types trade contracts of many qualities, with quasi-linear preferences and possibly multidimensional, continuously distributed types. A hedonic equilibrium is a price schedule on qualities together with an assignment of buyers and sellers to each other and to contracts, in which every assigned agent chooses optimally. Without quasi-linearity, Nöldeke and Samuelson describe matching and principal-agent problems by a generating function, whose implementation maps form a Galois connection between buyer and seller utility profiles.

- [Hedonic price equilibrium](hedonic-price-equilibrium.md)

## Generating functions and implementation maps

In matching, $\varphi(x,y,v)$ is the utility available to a buyer of type $x$ when a seller of type $y$ must receive $v$. In a principal-agent problem, $x$ is the agent's type, $y$ a decision and $v$ the transfer the agent pays. Implementation by a seller profile means that each buyer's assigned seller is optimal and delivers the prescribed utility.

The definitions below allow arbitrary topological spaces $X,Y$ and arbitrary real profiles (functions on the two spaces). In the source's compact metric setting, write $B(X)$ and $B(Y)$ for the bounded real profiles, ordered pointwise. For **nonempty** compact metric spaces $X$ and $Y$, the source claims that the implementation maps satisfy $\Phi:B(Y)\to B(X)$ and $\Psi:B(X)\to B(Y)$ (Section 3.1, Lemma 1) (not read; unverified). The definitions use extended real suprema and do not assume this claim.

- [Generating function](generating-function.md)
- [Quasilinear generating function](quasilinear-generating-function.md)
- [Uniqueness of the transfer](unique-transfer.md)
- [Inverse generating function](inverse-generating-function.md)
- [Applying the generating function to its inverse](apply-inverse-generating-function.md)
- [Applying the inverse to the generating function](inverse-after-generating-function.md)
- [Strict decrease of the inverse generating function](strict-decrease-of-the-inverse.md)
- [The implementation map $\Phi$](implementation-map-x.md)
- [The implementation map $\Psi$](implementation-map-y.md)
- [Implementation by a profile on $Y$](implementation-by-a-profile-on-y.md)
- [Implementation by a profile on $X$](implementation-by-a-profile-on-x.md)
- [The implementation maps form a Galois connection](the-implementation-maps-form-a-galois-connection.md)

In matching, the Galois connection says that no buyer can improve by matching with any seller at the seller's required utility exactly when no seller can improve at any buyer's required utility. The key facts about the inverse are its [strict decrease](strict-decrease-of-the-inverse.md) and the [identity recovering a transfer](inverse-after-generating-function.md).

## Related topics

- [Demand types in many-to-one matching](../many-to-one-matching/demand-types-in-many-to-one-matching/README.md): matching without transfers.

## Sources

- Pierre-André Chiappori, Robert J. McCann and Lars P. Nesheim, "Hedonic price equilibria, stable matching, and optimal transport: equivalence, topology, and uniqueness", Economic Theory (2010), Section 2.1. <https://doi.org/10.1007/s00199-009-0455-z>
- Georg Nöldeke and Larry Samuelson, "The implementation duality", Econometrica 86 (2018), 1283–1324, Sections 2–3.1 (not read; unverified). <https://doi.org/10.3982/ECTA13307>
