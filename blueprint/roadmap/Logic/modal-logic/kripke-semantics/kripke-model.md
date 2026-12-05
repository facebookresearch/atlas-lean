# Kripke model

A frame $F=(W,R)$ consists of a nonempty set $W$ of worlds and a binary relation $R$ on $W$. A model $M=(W,R,V)$ on that frame adds a valuation: for each atom $p$, the set $V(p)\subseteq W$ specifies the worlds at which $p$ is true. There is no seriality or reflexivity requirement on $R$.

Thus the frame can stay fixed while the valuation changes. For example, on the frame with one world $w$ and no edges, both $V(p)=\varnothing$ and $V(p)=\{w\}$ are possible. They give different truth values to $p$ at the same world.

## Sources

- Eric Pacuit, [*Frame Definability*](https://ml.pacuit.org/phil478-handouts/frame-def-handout.pdf), Definitions 1 and 2 (2023).
