# Regular affine processes

A time-homogeneous Markov process on $D = \mathbb{R}_+^m \times \mathbb{R}^n$, possibly killed (its transition laws $p_t(x, \cdot)$ on $D$ may have
mass less than one), is affine if the characteristic functions of its transition laws are exponential-affine in the initial state:
$P_te^{\langle u, \cdot\rangle}(x)$ $= e^{\phi(t, u) + \langle\psi(t, u), x\rangle}$ for purely imaginary $u$. It is regular if it is stochastically
continuous and the right-hand time derivative of $P_te^{\langle u, \cdot\rangle}(x)$ at $t = 0$ exists for all $x$ and all
$u \in \mathbb{C}_-^m \times i\mathbb{R}^n$, where $\mathbb{C}_-$ is the closed left half-plane, and is continuous at $u = 0$. The card also defines the admissible parameters of Duffie, Filipović and Schachermayer: diffusion, drift, killing and jump
characteristics that depend affinely on the state.

## Idea

Affine dependence on the initial state reduces the transition semigroup to the two functions $\phi$ and $\psi$. Duffie, Filipović and
Schachermayer study regular affine processes through the admissible parameters and generalized Riccati equations for $(\phi, \psi)$
(see Sources).

## Statements

- [Regular affine process](regular-affine-process.md)
- [Affine Markov process](affine-markov-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *The Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 2 (Definitions 2.1, 2.4, 2.5 and 2.6).
