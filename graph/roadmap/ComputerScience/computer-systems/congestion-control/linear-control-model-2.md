# Linear increase/decrease controls

Assemble the discrete-time model for `n > 0`
users sharing one bottleneck with positive target load `goal`. Each state is a real load
vector, total load is `total`, and admissible trajectories have nonnegative loads in every
slot. Every user receives the same binary feedback: `0` requests increase and `1` decrease.
The update is `aI + bI * x i` on increase and `aD + bD * x i` on decrease, using only the
user's previous load and that feedback, as specified by the existing `linearStep`.

The four examples are AIMD (`aI > 0`, `bI = 1`, `aD = 0`, `0 < bD < 1`), multiplicative
increase/decrease (`aI = aD = 0`, `bI > 1`, `0 < bD < 1`), additive increase/decrease
(`bI = bD = 1`, `aI > 0`, `aD < 0`), and multiplicative increase/additive decrease
(`aI = 0`, `bI > 1`, `aD < 0`, `bD = 1`). These are instances of the raw linear law;
additive-decrease trajectories must remain nonnegative. The source's clipped additive
decrease is separately represented by `aiadStep`.

Efficiency means total load is close to the goal; `efficientWithin` makes this qualitative
criterion precise at any supplied positive tolerance, without choosing a fixed tolerance.
Fairness convergence means the existing Jain index `fairness` tends to `1`.

## Sources

- D.-M. Chiu and R. Jain, "Analysis of the increase and decrease algorithms for congestion avoidance in computer networks", Computer Networks and ISDN Systems 17(1) (1989), 1–14, Sections 1.3–1.4. Nonemptiness and a positive goal are explicit model conditions. Increasing at equality with the goal follows `linearStep`'s declared convention; the source specifies strict underload and overload without assigning equality.
