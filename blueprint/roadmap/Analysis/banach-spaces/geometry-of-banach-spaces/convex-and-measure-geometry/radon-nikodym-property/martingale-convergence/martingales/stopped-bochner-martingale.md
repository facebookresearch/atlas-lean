# Stopping a discrete Bochner martingale preserves the martingale property

Let (\(M_{n}\)) be a martingale with values in a real or complex Banach space on a probability space and \(T\):\(\Omega\) → \(\mathbb{N}\) union {∞} satisfy {\(T\) ≤ \(n\)} in \(A_{n}\) for every \(n\). Then \(N_{n}\)=\(M_(min(n,T))\) is a Bochner-integrable adapted martingale, interpreting min(\(n\),∞)=\(n\).

## Proof outline

Each stopped variable is a finite sum on measurable stopping events and is integrable. Its next increment is 1_(\(T\)>\(n\))(\(M_{n+1}\)-\(M_{n}\)). The event {\(T\)>\(n\)} is \(A_{n}\)-measurable, so every \(A_{n}\)-set integral of this increment is zero.

## Depends on

- [Bochner-valued martingales](bochner-martingale.md)

## Proof depends on



## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Section 1.4 stopping-time convention and Lemma 1.16; explicit set-integral proof of the stopped martingale used there.
