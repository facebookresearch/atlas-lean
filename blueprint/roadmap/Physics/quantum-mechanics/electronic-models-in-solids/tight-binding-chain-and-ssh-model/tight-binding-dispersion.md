# Dispersion of the one-dimensional nearest-neighbour tight-binding chain

**Dispersion of the one-dimensional nearest-neighbour tight-binding chain** (Ashcroft and
Mermin, *Solid State Physics*, Chapter 10; Feynman, Leighton and Sands, *The Feynman Lectures
on Physics*, Vol. III, Section 13-2; Simon, *The Oxford Solid State Basics*, Chapter 11,
Section 11.2).

For real parameters $\varepsilon_0$, $t$, $a$ and wave number $k$, the dispersion is
$E(k) = \varepsilon_0 - 2t\cos(ka)$. For lattice spacing $a > 0$, the first Brillouin zone is
$[-\pi/a, \pi/a]$ and the hopping matrix element is $-t$. When also $t > 0$, this is the free
dispersion in
`Domains.Physics.QuantumMechanics.TightBindingImpurityChain.tightBinding_impurityChain`, with
$F = 0$, $A = t$, $E_0 = \varepsilon_0$ and $b = a$.
