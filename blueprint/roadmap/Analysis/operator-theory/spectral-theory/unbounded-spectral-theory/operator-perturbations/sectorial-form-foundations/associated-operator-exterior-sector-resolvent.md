# Exterior-sector resolvent bound for an associated operator

On a nonzero complex Hilbert space H: If t has vertex gamma and angle theta, every lambda outside the closed numerical sector S_(gamma,theta) lies in rho(T), and ||(lambda-T)^-1||≤1/dist(lambda,S_(gamma,theta)).

## Proof sketch

Choose a rotation exp(i alpha), \(|\alpha|<\pi/2-\theta\), separating lambda-gamma from the sector. The real diagonal of exp(i alpha)(t-lambda⟨,⟩) is at least c h_gamma[u]+delta||u||_H² with c,delta>0, hence coercive in Q. Its bounded form operator is invertible, so the form-resolvent formula gives lambda∈rho(T). For v∈D(T), |⟨v,(lambda-T)v⟩|≥dist(lambda,S)||v||²; Cauchy–Schwarz gives the norm estimate.

## Depends on

- [Representation of a closed sectorial form](closed-sectorial-form-representation.md)

## Proof depends on

- [The form-space formula for an associated resolvent](associated-sectorial-form-resolvent.md)
- [A coercive bounded Hilbert operator is invertible](complex-coercive-bounded-operator-inverse.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), V Theorem 3.2 and §3.10 exterior argument, printed pp. 267–268 and 280; VI Theorem 2.1, printed pp. 322–325; explicit rotated-form proof.
