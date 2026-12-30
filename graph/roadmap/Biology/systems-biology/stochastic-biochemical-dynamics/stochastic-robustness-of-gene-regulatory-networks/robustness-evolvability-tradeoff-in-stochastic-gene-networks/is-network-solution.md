# Linear Itô model for a fluctuating gene network

For a real drift matrix $A$,
fluctuations $D_l$, input matrix $B$ and driving processes $w_l$, the state $x$ starts
almost surely at $x_0$ and solves

$$dx = (Ax+Bv)\,dt + \sum_{l=1}^L D_l x\,dw_l.$$

The state and stimulus are jointly measurable, adapted and square integrable in time and
probability on finite intervals. The state has almost surely continuous paths. The drift is
integrable on each such interval and the diffusion coordinates are Itô-approximable. The
integral equation holds almost surely at each time. The noise law is specified separately.

## Sources

- [B.-S. Chen and Y.-P. Lin, *On the interplay between the evolvability and network robustness in an evolutionary biological network: a systems biology approach* (Eqs. 4–7 and 12–13) (not read; unverified)](<https://doi.org/10.4137/ebo.s8123>).
