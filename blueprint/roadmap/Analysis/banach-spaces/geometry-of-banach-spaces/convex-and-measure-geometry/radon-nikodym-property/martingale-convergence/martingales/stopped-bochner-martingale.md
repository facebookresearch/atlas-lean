# Stopping a discrete Bochner martingale preserves the martingale property

Let \((M_n)\) be a martingale with values in a real or complex Banach space on a probability space with filtration \((\mathcal A_n)\). Let \(T:\Omega\to\mathbb N\cup\{\infty\}\) satisfy \(\{T\le n\}\in\mathcal A_n\) for each \(n\). Then \(N_n=M_{\min(n,T)}\), with \(\min(n,\infty)=n\), is a Bochner-integrable adapted martingale.

## Proof outline

Each stopped variable is a finite sum over measurable stopping events, so it is integrable. Its next increment is \(\mathbf1_{\{T>n\}}(M_{n+1}-M_n)\). Since \(\{T>n\}\in\mathcal A_n\), the integral of this increment over any \(\mathcal A_n\)-measurable set is zero.

## Depends on

- [Bochner-valued martingales](bochner-martingale.md)

## Proof depends on



## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Section 1.4 stopping-time convention and Lemma 1.16; explicit set-integral proof of the stopped martingale used there.
