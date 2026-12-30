# The fixed-point operator of many-to-many matching

In a [finite many-to-many matching market](../many-to-many-matching/definitions/market.md), a pre-matching gives each firm and each worker a set of partners. The two sides need not agree. The operator $T$ updates all the sets at once: each agent chooses from the partners who would choose that agent if offered the chance. A fixed point is a pre-matching that this update leaves unchanged.

The two standard starts give one side every possible partner and the other side none. The $T$-algorithm can start at any pre-matching. If the iterates eventually stay at one pre-matching, it is a fixed point.

The finite market is the setting of Echenique and Oviedo. Some definitions below also apply to larger markets: a pre-matching only needs finite partner sets, and each starting assignment only needs the side offered in full to be finite.

- [Many-to-many pre-matchings](pre-matching.md)
- [When a pre-matching represents a matching](consistency.md)
- [Workers willing to add a firm](willing-workers.md)
- [Firms willing to hire a worker](willing-firms.md)
- [The update operator on pre-matchings](operator.md)
- [The fixed-point set of the many-to-many operator](fixed-point-set.md)
- [Starting with all firms offered to each worker](all-firms.md)
- [Starting with all workers offered to each firm](all-workers.md)
- [Stopping the $T$-algorithm](stopping.md)
- [The $T$-algorithm stops only at a fixed point](stopping-implies-fixed-point.md)
