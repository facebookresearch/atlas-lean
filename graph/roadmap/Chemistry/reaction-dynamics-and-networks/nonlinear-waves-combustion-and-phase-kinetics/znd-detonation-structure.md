# Zeldovich–von Neumann–Döring Detonation Structure Theorem

A steady one-dimensional detonation with one irreversible exothermic reaction is a lead shock to the von Neumann spike followed by a reaction zone along the Rayleigh line; such profiles exist exactly for speeds at least the Chapman–Jouguet speed.

Use the polytropic gases, notation, Rayleigh line and Chapman–Jouguet speed $D_{CJ}$ of [Chapman–Jouguet Detonation Tangency Theorem](chapman-jouguet-detonation-tangency.md). Let $\lambda \in [0,1]$ be the reaction progress variable, with specific internal energy $e(p,v,\lambda) = pv/(\gamma-1) - \lambda q$, $q>0$, and let the rate $r(p,v,\lambda)$ be continuous, locally Lipschitz in $\lambda$ on $[0,1)$, positive for $0 \le \lambda < 1$ and zero at $\lambda=1$. In the wave frame $\xi = x - Dt$, a steady ZND detonation of speed $D>0$ into the quiescent state $(p_1,v_1,\lambda=0)$ consists of

- a nonreactive shock at $\xi=0$ from $(p_1,v_1,0)$ to the von Neumann state $(p_N,v_N,0)$, the strong intersection of the Rayleigh line with the unreacted Hugoniot ($q$ replaced by $0$), and
- a smooth reaction zone on $\xi<0$ in which $(p,v,\lambda)(\xi)$ satisfies the partial Hugoniot relation with heat $\lambda q$, lies on the same Rayleigh line, and obeys $(D - u)\,d\lambda/d\xi = -r(p,v,\lambda)$, with $\lambda(0)=0$ and $\lambda \to 1$ as $\xi$ decreases (at a finite point or as $\xi\to-\infty$).

Then:

(i) A ZND profile exists if and only if $D \ge D_{CJ}$; it is unique up to translation, $\lambda$ is strictly monotone in the reaction zone, and the flow there is subsonic relative to the shock.

(ii) For $D>D_{CJ}$ the end state is the strong (subsonic) detonation point; for $D = D_{CJ}$ the end state is the Chapman–Jouguet point, the only case with sonic end state $D - u = c$.

(iii) No ZND profile ends at a weak detonation point: for every $D>D_{CJ}$ the reaction-zone path from the von Neumann state cannot reach the supersonic intersection of the Rayleigh line with the full Hugoniot.

## Context

The ZND model resolves the internal structure of a detonation, showing that the wave is a shock-triggered reaction zone with a pressure peak (the von Neumann spike) well above the Chapman–Jouguet pressure. It is the basis for detonation stability theory and for reaction-zone length estimates.

## Depends on

- [Chapman–Jouguet Detonation Tangency Theorem](chapman-jouguet-detonation-tangency.md)

## Proof depends on

- [Chapman–Jouguet Detonation Tangency Theorem](chapman-jouguet-detonation-tangency.md)

## Expansion

The steady conservation laws integrate to the Rayleigh line and the partial Hugoniot with heat $\lambda q$, so each state in the reaction zone is an intersection of two curves parametrized by $\lambda$. For $D>D_{CJ}$ the partial Hugoniots with $\lambda<1$ lie strictly inside the full one, hence meet the Rayleigh line in two distinct points, a subsonic and a supersonic one; the subsonic root starting at the von Neumann state is a Lipschitz function of $\lambda$, and the remaining scalar ODE for $\lambda$ with positive right-hand side has a unique monotone solution reaching $\lambda=1$. For $D=D_{CJ}$ the two roots merge only at $\lambda=1$; for $D<D_{CJ}$ the Rayleigh line misses the full Hugoniot so the path cannot be completed. Because the two root branches meet only where the discriminant vanishes, the subsonic branch never connects to the weak point, which proves (iii). Prerequisites are the Chapman–Jouguet tangency analysis, the nesting of partial Hugoniots in $\lambda$, implicit-function continuity of the subsonic root, and existence and uniqueness for the scalar progress ODE.

## Sources

- [W. Döring, Über den Detonationsvorgang in Gasen, Ann. Phys. 435 (1943) 421–436](https://doi.org/10.1002/andp.19434350605)
- [W. Fickett, Introduction to Detonation Theory, Univ. of California Press (1985), Ch. 2–4](https://doi.org/10.1525/9780520337725)
