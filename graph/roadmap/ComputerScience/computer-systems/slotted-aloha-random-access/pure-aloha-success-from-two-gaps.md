# Pure Aloha success probability from adjacent gaps

Consider a designated attempt in a random collection of packet transmissions at distinct start times. Each packet starting at $s$ occupies $[s,s+1)$, and the designated attempt succeeds exactly when its occupied interval intersects no other packet's. Suppose an immediately preceding and an immediately following attempt exist almost surely. Let $T_-$ be the elapsed time from the preceding start to the designated start and $T_+$ the elapsed time from the designated start to the following start. If $T_-$ and $T_+$ are independent and each has tail probability $e^{-Gx}$ at every $x\ge 0$, for a common rate $G>0$, then the designated attempt succeeds with probability $e^{-2G}$.

## Depends on

None.

## Proof depends on

- [Collision window for unit-length packets](unit-packet-collision-window.md)

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd ed., Prentice Hall, 1992, Section 4.2.4, pp. 287–288, Eq. (4.13) and its derivation with equal backlog in the two intervals. <https://web.mit.edu/dimitrib/www/Multiaccess_Data_Nets.pdf>
