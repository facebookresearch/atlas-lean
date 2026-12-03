# Daily balance of the bile salt pool

Bile salts cycle between the liver and the intestine several times a day, and a small fraction is lost in the feces on each pass. The pool stays the same size from day to day exactly when the liver makes as much new bile salt as is lost, so the fraction lost per pass equals daily synthesis divided by daily secretion.

**Setting.** A bookkeeping model over one day. The body holds a bile salt pool of $P>0$ grams, which the liver secretes into the intestine $N>0$ times a day, so the daily secretion is $D=NP$. Of each amount secreted, a fraction $f$ with $0<f<1$ is lost in the feces and the rest, $1-f$, is reabsorbed and returned to the liver (the enterohepatic circulation). The liver makes $S\ge0$ grams of new bile salt a day from cholesterol. Any other gain or loss is outside the model.

**Statement.**

1. The daily fecal loss is $L=fD=fNP$, and the pool changes over one day by $S-fNP$.
2. The pool is the same size at the end of the day as at the start if and only if $S=L$, that is $S=fNP$.
3. In that steady state the fraction lost per pass is $f=S/D=S/(NP)$, and the fraction reabsorbed is $1-S/D$.

## Context

Undergraduate biochemistry. The source gives a pool of 2 to 4 g that recycles 6 to 10 times a day, a daily secretion of 15 to 30 g, about 0.5 g lost in the feces each day, and about 0.5 g made each day from cholesterol to make up for that loss, with more than 95% of the bile salts reabsorbed. Item 2 is the statement that synthesis makes up for the loss. With $S=0.5$ g and $D$ between 15 and 30 g, item 3 gives a loss per pass between $1/60$ and $1/30$, about 1.7% to 3.3%, so about 97% to 98% is reabsorbed, in line with the source's more than 95%. The model treats each pass the same way and says nothing about where in the intestine bile salts are taken up, about bacterial changes to them, or about how synthesis is regulated.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1: each of the $N$ passes secretes $P$ grams and loses $fP$, so the day loses $NfP$; the day gains $S$; the change is the difference. Item 2 sets that change to zero. Item 3 divides $S=fNP$ by $NP>0$. With $S=0.5$: $0.5/30=1/60\approx1.7\%$ and $0.5/15=1/30\approx3.3\%$.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 18, "Cholesterol, Lipoprotein, and Steroid Metabolism", Section V.D, "Enterohepatic circulation": bile salts secreted into the intestine are efficiently reabsorbed (more than 95%) and reused; the total bile salt in circulation is 2 to 4 g and recycles 6 to 10 times daily, so the total daily secretion into the duodenum is 15 to 30 g; only about 0.5 g is excreted in the feces each day, and to compensate for this loss about 0.5 g is synthesized daily from cholesterol in the liver.
