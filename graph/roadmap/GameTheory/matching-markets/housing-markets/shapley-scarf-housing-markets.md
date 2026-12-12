# Shapley-Scarf housing markets

A housing market has $n \ge 1$ agents, each owning one house, and strict preferences of each agent over all houses. An allocation is a
bijection from agents to houses. A nonempty coalition $T$ weakly blocks an allocation if some reallocation of $T$'s own houses among $T$
makes every member weakly better off and some member strictly better off; it strictly blocks it if it makes every member strictly better
off. The strict core is the set of allocations not weakly blocked by any coalition, and the weak core the set of allocations not strictly blocked by any coalition. The core of Shapley and Scarf is the weak core.

## Remarks

The source's claims beyond the statement above. The strict core is contained in the weak core: see [Strict Core subset weak Core](strict-core-subset-weak-core.md). The inclusion can be strict even with strict preferences: see [Three Agent Market strict Core ssubset weak Core](three-agent-market-strict-core-ssubset-w.md) and [Rotation mem weak Core diff strict Core](rotation-mem-weak-core-diff-strict-core.md).

## Sources

- L. Shapley and H. Scarf, *On Cores and Indivisibility*, J. Math. Econ. 1 (1974), 23–37, §2, p. 25 (the market and its core). <https://rohitvaish.in/data/Papers/%5BShapley,Scarf%5D%20On%20Cores%20and%20Indivisibility.pdf>
- F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University Press, 2016, §14.3.1, p. 347 (weak and strong blocking, the strict core and the weak core, after Roth and Postlewaite 1977). <https://www.cse.unsw.edu.au/~haziz/comsoc.pdf>
