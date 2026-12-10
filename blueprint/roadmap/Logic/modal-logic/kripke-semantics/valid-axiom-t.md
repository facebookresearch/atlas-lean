# Axiom T is valid on reflexive Kripke models

On a reflexive frame every world is one of its own successors. For **every** valuation on that frame and every [modal formula](formula.md) $\varphi$, the [axiom T](axiom-t.md) instance $\Box\varphi\to\varphi$ holds at every world.

More precisely, let $F=(W,R)$ be a frame with $Rww$ for every $w\in W$. Choose any valuation $V$ and write $M=(W,R,V)$. If $M,w\models\Box\varphi$, then $M,v\models\varphi$ for every $v$ with $Rwv$, by the [satisfaction clause for the box](satisfies.md). Taking $v=w$ gives $M,w\models\varphi$. This proves the object-language implication at $w$ and hence its [global validity in $M$](valid.md). No derivation or set of premises is involved.

**What fails without reflexivity?** Let $W=\{w\}$, $R=\varnothing$, and let $p$ be an atom with $V(p)=\varnothing$. Then $M,w\models\Box p$ because there are no successors, while $M,w\not\models p$. So $M,w\not\models(\Box p\to p)$. Changing only the valuation to $V(p)=\{w\}$ makes this instance true; it does not make $R$ reflexive.

## Sources

- Open Logic Project, [*Frame Definability*](https://builds.openlogicproject.org/content/normal-modal-logic/frame-definability/frame-definability.pdf), revision 17052d6 (2026), §frd.1 and Theorem frd.1, row T, with the one-world example following it.
