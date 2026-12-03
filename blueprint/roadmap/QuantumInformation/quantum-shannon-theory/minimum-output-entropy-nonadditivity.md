# Nonadditivity of minimum output entropy

There are finite-dimensional complex channels Φ and Ψ for which H_min(Φ ⊗ Ψ) < H_min(Φ)
+ H_min(Ψ), where H_min(Φ) = min_ρ H(Φ(ρ)) and logarithms are base two.

## Proof sketch

Follow the Aubrun–Szarek–Werner proof presented by Watrous. Dvoretzky concentration and
a Lipschitz-extension argument give an isometry V : ℂ^{n²} → ℂ^n ⊗ ℂ^{n²} whose every
pure-state output lies within K/n in Hilbert–Schmidt norm of I/n. This bounds each
conjugate channel’s minimum entropy below by log₂ n − K²/(n ln 2). A maximally entangled
input for the conjugate pair gives minimum entropy at most 2 log₂ n − (log₂ n − 2)/n.
Choose log₂ n > 2K²/ln 2 + 2. Hastings proved the theorem originally; this is the
specific later proof used here.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)
- [Von Neumann entropy and Holevo information](classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Expansion

- Watrous7.50–7.52 random-channel concentration/entropy estimates require separate source leaves

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Theorem 7.49; Lemmas 7.46, 7.50–7.52 and proof, pp.451–459; bibliographical notes p.463 explicitly attribute this proof to Aubrun–Szarek–Werner.
