# Polar decomposition of a bounded real Hilbert operator

For a bounded real linear operator T:H→K between real Hilbert spaces, |T|=(T*T)^(1/2) is a bounded positive real operator and there is a unique real partial isometry U with initial space(ker T)^orthogonal, final space closure(ran T), T=U|T| and U=0 on ker T.

## Proof sketch

The real C*-algebra B(H) has the positive real square root. The equality |||T|x||²=⟨T*T x,x⟩=||Tx||² defines an isometry |T|x↦Tx on ran|T|. Extend it by real Hilbert completion to its closure(ker T)^orthogonal and put it zero on the orthogonal kernel. The equation and uniqueness follow on the dense range of |T|, and its range closure is the stated final space. This proof uses actual real operators throughout.

## Depends on

- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)
- [Continuous functional calculus in a real C*-algebra](../hilbert-modules-and-complexification/real-continuous-functional-calculus.md)

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../../../../operator-theory/bounded-operators/hilbert-adjoint-operator.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.5.2.1–I.5.2.3 polar isometry construction, with I.1.5 real Hilbert spaces.
