# Naive Bayes with positive probabilities is logistic in its posterior

With two classes, finitely many binary features and strictly positive prior and conditional
probabilities, the posterior probability of the class `true` is the logistic function of an affine
function of the features. Without positivity the posterior can be exactly `0` or `1`, which no
finite logistic score gives (with prior weight $0$ on `true` the posterior of `true` is $0$, which no
logistic score gives, since $0 < \sigma < 1$).
