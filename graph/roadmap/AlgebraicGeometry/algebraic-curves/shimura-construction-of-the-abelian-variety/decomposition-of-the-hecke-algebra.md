# Decomposition of the Hecke algebra of the modular Jacobian

Let $\mathfrak{T}$ be the [Hecke algebra](hecke-algebra-of-the-modular-jacobian.md) of the Jacobian $J$ of the modular
curve of a group $\Gamma$ of level $N$, and $\mathfrak{R}$ its radical. Then $\mathfrak{T}$ is finite-dimensional over
$\mathbb{Q}$, and

$$\mathfrak{T} = \mathfrak{R} \oplus \mathfrak{S}$$

as $\mathbb{Q}$-vector spaces, for a commutative semisimple $\mathbb{Q}$-subalgebra $\mathfrak{S}$ of $\mathfrak{T}$. Writing
$\mathfrak{K}_1, \dots, \mathfrak{K}_r$ for the simple components of $\mathfrak{S}$, so that
$\mathfrak{S} = \mathfrak{K}_1 \oplus \dots \oplus \mathfrak{K}_r$, each $\mathfrak{K}_i$, a commutative simple algebra, is a field.

Shimura states the decomposition at the start of the proof of Theorem 1, with no further argument; the finite
dimensionality, implicit there, comes from that of $\mathrm{End}(J) \otimes \mathbb{Q}$.

## Depends on

- [Hecke algebra of the Jacobian of a modular curve](hecke-algebra-of-the-modular-jacobian.md)

## Proof depends on

- [Hecke algebra of the Jacobian of a modular curve](hecke-algebra-of-the-modular-jacobian.md)
- [Hecke operators on cusp forms and Hecke endomorphisms of the Jacobian](hecke-operators-and-hecke-endomorphisms-under-mu.md), for the comparison of the $\xi_n$ with the $T_n$
- [Period-lattice presentation of the modular Jacobian](period-lattice-presentation-of-the-modular-jacobian.md)

## Expansion

The [period-lattice presentation of the modular Jacobian](period-lattice-presentation-of-the-modular-jacobian.md) gives the complex-torus model for the finite-dimensionality and faithfulness arguments. It remains to show how the action on the lattice gives finite dimensionality of $\mathrm{End}(J)\otimes\mathbb{Q}$ and how the action on holomorphic $1$-forms detects rational endomorphisms; establish commutativity of the $T_n$ and transfer it to the $\xi_n$; and supply the Wedderburn–Malcev splitting and the finite-product-of-fields description of the semisimple complement.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 526, proof of Theorem 1 ($\mathfrak{T} = \mathfrak{R} \oplus \mathfrak{S}$, with $\mathfrak{S}$ commutative
  semisimple and simple components $\mathfrak{K}_1, \cdots, \mathfrak{K}_r$).
- R. Farnsteiner, *The Theorem of Wedderburn–Malcev: $H^2(A,N)$ and Extensions*, lecture notes, Universität Bielefeld,
  15 December 2005: p. 1, the structure of $A/\mathrm{Rad}(A)$ and part (1) of the Theorem.
- H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, in Current Developments in Mathematics, 1995,
  International Press, 1994, pp. 1–154; read in the authors' version of 9 September 2007: §1.3 (the Hecke operators
  commute) and §1.6, paragraph "Hecke rings over $\mathbb{Q}$" (the rational Hecke algebra, in general not semisimple).
