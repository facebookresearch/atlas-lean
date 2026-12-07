# Tight-binding chain with a single impurity site

The nearest-neighbour tight-binding Hamiltonian on the integer lattice with site energy $E_0$ and hopping amplitude $A$, except that the site at the origin has energy $E_0+F$; it acts on all amplitude sequences and restricts to a bounded self-adjoint operator on square-summable ones.

**Definition.** Let $E_0\in\mathbb R$, $A>0$ and $F\in\mathbb R$. For a sequence $a=(a_n)_{n\in\mathbb Z}$ of complex amplitudes put

$$
(H_Fa)_n=(E_0+F\delta_{n0})\,a_n-A\,(a_{n+1}+a_{n-1})\qquad(n\in\mathbb Z),
$$

where $\delta_{n0}$ is $1$ for $n=0$ and $0$ otherwise. This defines a linear map $H_F:\mathbb C^{\mathbb Z}\to\mathbb C^{\mathbb Z}$, which maps $\ell^2(\mathbb Z)$ into itself and is there a bounded self-adjoint operator with $\|H_F-E_0\|\le2A+|F|$. A *formal solution of energy* $E\in\mathbb R$ is a sequence $a$ with $H_Fa=Ea$; an *eigenvector* is a formal solution that lies in $\ell^2(\mathbb Z)$ and is not zero. With lattice spacing $b>0$, site $n$ sits at $x_n=nb$.

For $F=0$ the plane waves $a_n=e^{iknb}$ are formal solutions of energy $E_0-2A\cos kb$, which sweeps out the band $[E_0-2A,E_0+2A]$. Feynman plots the band for positive $A$ and notes that a negative $A$ only inverts the curve; the assumption $A>0$ loses nothing, since replacing $a_n$ by $(-1)^na_n$ turns hopping $-A$ into $+A$ and leaves the site energies alone. The operator is Feynman's model of an electron in a one-dimensional crystal with one impurity atom, where for simplicity the hopping to and from the impurity is the same as elsewhere.

## Depends on

None.

## Proof depends on

None.

## Expansion

Boundedness follows from $\|a_{\cdot+1}\|_2=\|a_{\cdot-1}\|_2=\|a\|_2$ and $|F\,a_0|\le|F|\,\|a\|_2$; self-adjointness from the fact that the two shifts are adjoint to each other and the diagonal part is real.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 13-1, 13-2 and 13-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_13.html#Ch13-S6)); the source writes the amplitude equations of an electron on a one-dimensional lattice, with one atom of different energy in its Eq. (13.28).
