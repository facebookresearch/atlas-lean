# When a biomedical score moves to another site

**Undergraduate course.** Start with algebra, introductory probability and enough programming to count rows in a table. By the end you can specify a prediction at an index time, audit a split, and explain how a score can be right about a pool of encounters and wrong about each institution. All examples below are invented. A probability is a forecast, not an instruction to act or evidence of patient benefit.

Harvard DBMI’s [Artificial Intelligence research area](https://dbmi.hms.harvard.edu/research-areas/artificial-intelligence) names the field, not this syllabus. The sequence adapts problem formulation, representation, overfitting and generalization from [MIT 6.036, Course Description](https://ocw.mit.edu/courses/6-036-introduction-to-machine-learning-fall-2020/) and comparison of calibration, discrimination and external validation from [Vrije Universiteit Amsterdam, Clinical Prediction Models and Machine Learning, days 1–2](https://vu.nl/en/education/professionals/courses-programmes/clinical-prediction-models-and-machine-learning/curriculum).

## 1. What can the predictor know?

An encounter begins at time zero. At noon (the **index time**), issue a forecast of whether a specified event will first occur in the next seven days among encounters still event-free. An image already released by noon is eligible; an image taken before noon but released tomorrow is not. A predictor must give the same score for any two histories identical in the information available by noon. A label may use later information because it answers a *future* question. Use the [biostatistics course](../biostatistics-undergraduate.md) for endpoint construction and incomplete follow-up; unknown is not a negative label.

**Exercise.** Take two invented histories with identical noon information. In one, the final report says the event occurred; in the other it did not. A rule that uses that final report outputs different scores. Which hypothesis failed? Availability at the index time, even if the report sits beside the original image in the same file.

## 2. Turn a record into a pair, not an answer key

Given the index-time rule, choose a representation $X$ and a binary label $Y$. For the *same* future outcome, an image feature could be a count of bright regions in an invented image; a text feature could count a word in an already available note; a tabular feature could be the count of prior visits. A blank note is not a note containing zero mentions unless the recording convention says so. Fix the feature map on training data and use the same map when scoring elsewhere. Nothing requires two sites to use the same coding conventions in practice.

**Exercise.** A toy image has two bright regions, a note has one occurrence, and the row records three prior visits. The vector is $(2,1,3)$, not $(2,1,3,Y)$. If a different site stores a missing visit count as zero, construct two histories the encoder now confuses: no prior visits and an unobserved history.

## 3. Fit a rule, then freeze it

Optional background, not prerequisites: the worked classifiers in [Statistical pattern recognition](../statistical-pattern-recognition.md) and the [Bayes classifier route](../../../blueprint/roadmap/ComputerScience/machine-learning/supervised-learning/bayes-classifier/README.md). Here the aim is a probability $f(X)$, not the most likely class. Supervised learning fits a rule using training pairs. A useful comparator ignores $X$ and always predicts the training event fraction. With three events in twelve training examples that comparator is $1/4$. A second rule can report a separate fraction for each feature category with nonzero training count. Specify a fallback, such as the training fraction, for unseen categories.

Give every subject to **at most one** of training, validation and test. To assess later predictions for new subjects, order index times across the sets as well. Training labels must have matured before fitting, validation labels before model selection, and the test outcomes must not choose the features, thresholds or model. Hold out the target site entirely if the claim concerns a site unseen during development. See [scikit-learn 1.7, grouped folds](https://scikit-learn.org/1.7/modules/cross_validation.html#group-k-fold) and [time-ordered splits](https://scikit-learn.org/1.7/modules/cross_validation.html#time-series-split): neither constraint alone enforces both.

**Exercise.** One invented encounter yields two identical image tiles. A row-wise split puts one tile in training and one in test. A lookup can recognize the test tile without learning anything about a new subject. A chronological split can make the same mistake at a repeat visit. Specify a unit-disjoint, forward-time test and name which returning subjects it no longer represents.

## 4. Four fractions from one threshold

Fix a threshold *before* testing: call a score at least $1/2$ positive. Use the [confusion-count convention](../../../blueprint/roadmap/ComputerScience/machine-learning/supervised-learning/bayes-classifier/error-and-cost-from-confusion-counts.md): the first subscript is truth and the second is the threshold prediction, so $(TP,FN,FP,TN)=(N_{11},N_{10},N_{01},N_{00})$. Sensitivity is $TP/(TP+FN)$, specificity is $TN/(TN+FP)$, positive predictive value is $TP/(TP+FP)$ and negative predictive value is $TN/(TN+FN)$. The first two condition on the truth, the last two on the prediction. A zero denominator gives no empirical fraction. Compare [Fawcett (2006)](https://doi.org/10.1016/j.patrec.2005.10.010), [open text, §2, Fig. 1](https://www.math.ucdavis.edu/~saito/data/roc/fawcett-roc.pdf).

**Exercise.** At site A in the table below, $(TP,FN,FP,TN)=(12,2,8,18)$. Report the four fractions in that order: $6/7$, $9/13$, $3/5$, $9/10$. Why are the first and third different? The twelve detected events are divided by fourteen actual events or twenty positive predictions. If no score crosses the threshold, PPV is unavailable, not zero.

## 5. Does a score rank, agree, or predict well on average?

Use AUC to ask whether a uniformly chosen positive ranks above an independently chosen negative, counting ties as half, with both classes present. It depends on ordering, not the units on the score axis ([Fawcett, §§4.1 and 7](https://www.math.ucdavis.edu/~saito/data/roc/fawcett-roc.pdf)). **Calibration** instead compares the event fraction to the forecast among examples receiving that forecast. Use the [site reliability table](../../../blueprint/roadmap/ComputerScience/machine-learning/distribution-shift-and-robustness/site-reliability-table.md); average the forecasts as well as the labels if a bin contains *different* scores.

For probability accuracy, average the one-indicator **Brier loss**, $(q-y)^2$, over held-out examples. Lower is better. Truthful probabilities minimize expected loss, not necessarily the loss on one observed draw. [Gneiting and Raftery (2007)](https://doi.org/10.1198/016214506000001437), [§3.1, Example 1, p. 363 in the open text](https://courses.cs.duke.edu/spring17/compsci590.2/Gneiting2007jasa.pdf) use a **reward**: the negative sum of squared errors over all categories. For binary outcomes its negative is twice our loss because the event and nonevent coordinate errors have the same square.

**Exercise.** Relabel the two scores in the table as $1/10$ and $9/10$. No pair changes order, so AUC is unchanged. The pooled observed fractions stay $1/4$ and $3/4$: the relabeling destroys pooled calibration. Conversely, a constant forecast equal to the pooled event fraction is calibrated here but ties every pair.

## 6. Capstone: sign the audit, not the deployment order

The score, bins, index time and outcome definition are fixed; labels are complete. Each cell below gives **events / encounters**. Reconstruct the fractions from the counts rather than averaging the printed percentages. No hospital observations are represented.

| Forecast | Site A | Site B | Pooled |
|---|---:|---:|---:|
| $1/4$ | $2/20=1/10$ | $8/20=2/5$ | $10/40=1/4$ |
| $3/4$ | $12/20=3/5$ | $18/20=9/10$ | $30/40=3/4$ |

Within **each** score bin the A event fraction is $3/20$ below the forecast and B's is $3/20$ above. Equal counts within each bin cancel these signed errors. Thus neither site is empirically calibrated; the pool is exactly calibrated. The same number, $1/4$, is the forecast issued to everyone in the low bin, the observed fraction for the pool, and **not** the observed fraction for either site. These are statements about different denominators, not three estimates of one universal probability. Twenty encounters per cell establish the table arithmetic, not population miscalibration at a real site.

As a scoring check, the low pooled bin contains ten errors of magnitude $3/4$ and thirty of magnitude $1/4$. The high bin reverses the outcomes and has the same mean square. Pooled Brier loss is $3/16$, versus $1/4$ for a constant forecast of $1/2$. Better probability loss is not proof that acting on this score improves outcomes.

**Frontier exercise (empirical).** Could an imaging score still rank encounters at an unfamiliar hospital after separating image acquisition from outcome labeling? [Zech et al. (2018), Methods: “Preprocessing: Generating labels for pathology” and Results: “Hospital system and department prediction”](https://journals.plos.org/plosmedicine/article?id=10.1371/journal.pmed.1002683) motivate the question: image characteristics can identify the source hospital, and labels were obtained from reports. A frozen model, a new site, a common independently assessed reference outcome and site- and acquisition-stratified results with uncertainty would test this claim for that setting. The finite table cannot answer it.

**Programming exercise.** Write a function taking four `(site, score, events, total)` rows and returning each site curve and the pooled curve. Pool by adding counts. Change one total while keeping its event count fixed to show why averaging site fractions can fail; return “unavailable” for an empty bin.

**Exit to the [graduate course](graduate.md):** hand in the timestamped feature/endpoint specification, the split by unit, site and time, the four threshold denominators, one score transformation that preserves ranking but breaks calibration, and the two-bin audit with a named target population. The graduate course assumes you can produce all five without fitting another model. [Reuse and formalization plan](README.md).
