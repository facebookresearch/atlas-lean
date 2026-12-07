# Daily balance of the bile salt pool

Bile salts cycle between the liver and the intestine several times a day, and a small fraction is lost in the feces on each pass. The pool stays the same size from day to day exactly when the liver makes as much new bile salt as is lost, so the fraction lost per pass equals daily synthesis divided by daily secretion.

**Setting.** A bookkeeping model over one day. The body holds a bile salt pool of $P>0$ grams, which the liver secretes into the intestine $N>0$ times a day. Each pass secretes the start-of-day pool $P$, so the daily secretion is $D=NP$. Of each amount secreted, a fraction $f$ with $0<f<1$ is lost in the feces and the rest, $1-f$, is reabsorbed and returned to the liver (the enterohepatic circulation). The liver makes $S\ge0$ grams of new bile salt a day from cholesterol. Any other gain or loss is outside the model.

**Statement.**

1. The daily fecal loss is $L=fD=fNP$, and the pool changes over one day by $S-fNP$.
2. The pool is the same size at the end of the day as at the start if and only if $S=L$, that is $S=fNP$.
3. In that steady state the fraction lost per pass is $f=S/D=S/(NP)$, and the fraction reabsorbed is $1-S/D$.

## Context

Undergraduate biochemistry. A review of bile acid metabolism gives a pool of 2 to 4 g that recycles 6 to 10 times a day, a daily transport of 20 to 40 g, about 0.2 to 0.6 g lost in the feces each day, and says that this amount must be replaced by new synthesis from cholesterol, with about 95% of the bile salts reabsorbed. Item 2 is the statement that synthesis makes up for the loss. With $S$ between 0.2 and 0.6 g and $D$ between 20 and 40 g, item 3 gives a loss per pass between $0.2/40=1/200$ (0.5%) and $0.6/20=3\%$, so at least 97% is reabsorbed, in line with the source's about 95%. The model treats each pass the same way and says nothing about where in the intestine bile salts are taken up, about bacterial changes to them, or about how synthesis is regulated.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1: each of the $N$ passes secretes $P$ grams and loses $fP$, so the day loses $NfP$; the day gains $S$; the change is the difference. Item 2 sets that change to zero. Item 3 divides $S=fNP$ by $NP>0$. With $S$ between 0.2 and 0.6 g and $D$ between 20 and 40 g, the extremes are $0.2/40=1/200=0.5\%$ and $0.6/20=3\%$.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 18, "Cholesterol, Lipoprotein, and Steroid Metabolism", Section V.D, "Enterohepatic circulation": bile salts secreted into the intestine are efficiently reabsorbed (more than 95%) and reused; the total bile salt in circulation is 2 to 4 g and recycles 6 to 10 times daily, so the total daily secretion into the duodenum is 15 to 30 g; only about 0.5 g is excreted in the feces each day, and to compensate for this loss about 0.5 g is synthesized daily from cholesterol in the liver.
- T. Q. de Aguiar Vallim, E. J. Tarling and P. A. Edwards, "Pleiotropic Roles of Bile Acids in Metabolism", *Cell Metabolism* 17(5) (2013) 657–669, <https://doi.org/10.1016/j.cmet.2013.03.013>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3654004/>, section "Bile Acid Synthesis and the Enterohepatic Circulation": the human bile acid pool is approximately 2 to 4 g; recycling between the liver and intestine occurs 6 to 10 times each day and transports 20 to 40 g; approximately 0.2 to 0.6 g is excreted in the feces each day, an amount that must be replenished by de novo synthesis from cholesterol; most (about 95%) of the bile salts secreted into the duodenum are reabsorbed in the distal ileum.
