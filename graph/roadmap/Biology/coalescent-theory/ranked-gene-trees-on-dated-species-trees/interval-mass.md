# Interval Mass

For populations $P$, prefix length $q$, and interval length $t\ge0$, the
ordered waiting-time weight for no merger is $I(q,0,t)=\exp(-\lambda(q)t)$. For $m+1$
prescribed mergers, if $q\lt n-1$ and the next prefix fits $P$, the weight is

$$I(q,m+1,t)=\int_0^t \exp(-\lambda(q)u) I(q+1,m,t-u)\,du.$$

Otherwise it is zero. The rate of the prescribed pair is one; $\lambda(q)$ counts *all*
eligible pairs. The final no-merger stretch is included. For general real $t$ the definition
uses the oriented interval integral, not a probability interpretation.
