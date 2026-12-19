# Sequential commutation and amalgamated free products

Let $M= N_1*_B N_2$, and $u_i\in \mathcal{H}(N_i)$ such that $E_B(u_i^k)=0$ for all $k\in \mathbb{N}$. Suppose $v_i\in \mathcal{H}(M^\mathcal{U})$ such that $u_i\sim_{M^\mathcal{U}} v_i$ and $E_{B^\mathcal{U}}(v_i^k)=0$ for all $k \in \mathbb{N}$. Then is $v_1$ freely independent from $v_2$?

Use the [tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md).

## Literature status

**Open (source-reported).** Checked 2026-11-30. The v3 survey records this question as open. This is an attributed source status, not a proof that no later solution exists.

**Scope of progress.** Source: proven for commutants (Houdayer-Ioana).

## Definitions and scope

Use [Sequential commutation orbits and diameter](../sequential-commutation-conventions.md).

Use [Finite-order independence and lifting unitaries](../independence-and-lifting-conventions.md).

The moment conditions use positive powers. If a convention includes zero in $\mathbb N$, replace those two occurrences by $k\geq1$: the zero power would force $E_B(1)=0$.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Sequential commutation orbits and diameter](../sequential-commutation-conventions.md)
- [Finite-order independence and lifting unitaries](../independence-and-lifting-conventions.md)
- [Vanishing positive conditional moments](vanishing-positive-conditional-moments.md)

## Proof depends on

No solution is assumed by this question node. A selected resolution must supply its own proof prerequisites.

## Expansion


The [vanishing positive conditional moments](vanishing-positive-conditional-moments.md) page isolates the conditions on $u_i$ over $B$ and on $v_i$ over $B^{\mathcal U}$. The chain definition in the survey (p. 3) requires the intermediate unitaries to be Haar but does not impose those conditional-moment conditions on them. Problem 27 (p. 4) cites a result for commutants; a proof or counterexample for the general finite-chain question remains to be supplied.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 27 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).

Discovery cross-reference: `AMR-153-0027` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
