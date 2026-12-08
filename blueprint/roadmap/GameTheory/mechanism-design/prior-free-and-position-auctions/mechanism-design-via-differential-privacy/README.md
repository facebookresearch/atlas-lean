# Mechanism design via differential privacy

A differentially private mechanism lets no single participant change the distribution of outcomes by more than a small factor, so truthful reporting is approximately dominant for every utility, coalitions gain little, and repeated runs stay controlled. The exponential mechanism, which samples outcomes with probability exponential in their score, provides such guarantees over any measurable outcome space; choosing a single price this way earns revenue within a logarithmic term of the best fixed-price revenue.

## Idea

A bounded multiplicative change in the output distribution bounds the change in every non-negative expectation, which is all an incentive argument needs. The exponential bias toward high scores loses only an additive amount when the outcomes near the optimum have non-negligible base measure, as near-optimal prices do in unlimited-supply auctions.

## Statements

- [A private single-price auction earns nearly the optimal fixed-price revenue](a-private-single-price-auction-earns-nearly-the-optimal-fixed-price-revenue.md)
- [The exponential mechanism over a measure space](the-exponential-mechanism-over-a-measure-space.md)
- [Privacy of the exponential mechanism over a measure space](privacy-of-the-exponential-mechanism-over-a-measure-space.md)
- [Differential privacy gives approximate truthfulness](differential-privacy-gives-approximate-truthfulness.md)
- [Differential privacy gives collusion resistance](differential-privacy-gives-collusion-resistance.md)
- [Differential privacy composes over repeated mechanisms](differential-privacy-composes-over-repeated-mechanisms.md)
- [Accuracy of the exponential mechanism over a measure space](accuracy-of-the-exponential-mechanism-over-a-measure-space.md)

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Sections 1–4.
