# Daily balance of the bile salt pool

The model assigns a positive daily recycling frequency to the bile salt pool and a fecal loss fraction strictly between zero and one to each pass. The end-of-day pool equals the start-of-day pool exactly when daily synthesis equals daily fecal loss. In that case, the fraction lost per pass equals daily synthesis divided by daily secretion.

**Setting.** A bookkeeping model over one day. The quantities $P,N,f,S$ are real numbers, with $N$ interpreted as a real-valued daily recycling frequency. The body holds a bile salt pool of $P>0$ grams, which the liver secretes into the intestine $N>0$ times a day. Each pass secretes the start-of-day pool $P$, so the daily secretion is $D=NP$. Of each amount secreted, a fraction $f$ with $0<f<1$ is lost in the feces and the rest, $1-f$, is reabsorbed and returned to the liver (the enterohepatic circulation). The liver makes $S\ge0$ grams of new bile salt a day from cholesterol. Any other gain or loss is outside the model. The end-of-day pool is $P_{\mathrm{end}}=P+S-L$, where $L=fD$ is the daily fecal loss.

**Statement.**

1. The daily fecal loss is $L=fD=fNP$, and the pool changes over one day by $S-fNP$.
2. The pool is the same size at the end of the day as at the start if and only if $S=L$, that is $S=fNP$.
3. In that steady state the fraction lost per pass is $f=S/D=S/(NP)$, and the fraction reabsorbed is $1-S/D$.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 18, "Cholesterol, Lipoprotein, and Steroid Metabolism", Section V.D, "Enterohepatic circulation": bile salts secreted into the intestine are efficiently reabsorbed (more than 95%) and reused; the total bile salt in circulation is 2 to 4 g and recycles 6 to 10 times daily, so the total daily secretion into the duodenum is 15 to 30 g; only about 0.5 g is excreted in the feces each day, and to compensate for this loss about 0.5 g is synthesized daily from cholesterol in the liver.
- T. Q. de Aguiar Vallim, E. J. Tarling and P. A. Edwards, "Pleiotropic Roles of Bile Acids in Metabolism", *Cell Metabolism* 17(5) (2013) 657–669, <https://doi.org/10.1016/j.cmet.2013.03.013>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3654004/>, section "Bile Acid Synthesis and the Enterohepatic Circulation": the human bile acid pool is approximately 2 to 4 g; recycling between the liver and intestine occurs 6 to 10 times each day and transports 20 to 40 g; approximately 0.2 to 0.6 g is excreted in the feces each day, an amount that must be replenished by de novo synthesis from cholesterol; most (about 95%) of the bile salts secreted into the duodenum are reabsorbed in the distal ileum.
