# Hilbert's twenty-third problem

Hilbert's twenty-third problem, "Further development of the methods of the calculus of variations", is not a single question. Hilbert writes that he closes his list "with a general problem, namely with the indication of a branch of mathematics repeatedly mentioned in this lecture", one that in his opinion does not receive the appreciation that is its due. He describes the calculus of variations as, in the widest sense, the theory of the variation of functions, an extension of the differential and integral calculus. The problem is a programme and has no single statement.

**What Hilbert adds.** The text of the problem contains mathematics of its own. For the simplest problem, to minimize $J = \int_a^b F(y', y; x)\, dx$ among functions with given values at $a$ and $b$, Hilbert introduces the integral

$$J^* = \int_a^b \bigl\{ F(p, y; x) + (y' - p)\, F_p(p, y; x) \bigr\}\, dx$$

and asks how the function $p(x, y)$ must be chosen for $J^*$ to be independent of the path of integration. The answer is a partial differential equation of the first order for $p$, whose characteristics are the solutions of the [Euler–Lagrange equation](../euler-lagrange-equation.md) of $J$. From the independence of $J^*$ he derives Weierstrass's formula for the difference $J(y) - J(\bar{y})$ and with it sufficient conditions for a minimum, without the second variation. This is [Hilbert's invariant integral](hilbert-invariant-integral.md). Hilbert then carries the construction over to double integrals.

**The standard modern reading.** The problem is read as a call to develop the calculus of variations, and its sequel is the modern form of the subject. Two of its main lines are asked for in the list itself. The existence of minimizers, by what became the direct method, is the content of the twentieth problem, and their regularity that of the nineteenth. Other parts of the subject have pages of their own, among them the Euler–Lagrange equation and [Noether's theorem](../../../../../Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/noether-point-symmetry-charge.md) on symmetries and conserved quantities.

## Depends on

- [Euler–Lagrange equation](../euler-lagrange-equation.md)
- [Hilbert's invariant integral](hilbert-invariant-integral.md)
- [Noether's theorem for point symmetries of a mechanical Lagrangian](../../../../../Physics/classical-mechanics/particles-and-oscillations/noether-symmetries-and-conservation/noether-point-symmetry-charge.md)

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 23, pp. 472–478. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- G. Stampacchia, *Hilbert's twenty-third problem: extensions of the calculus of variations*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 611–628.
- M. Giaquinta and S. Hildebrandt, *Calculus of Variations I* and *Calculus of Variations II*, Grundlehren der mathematischen Wissenschaften, Springer, 2004.
