# Feature Scale

The preprocessing for one feature is either identity (an encoded coordinate), percentile
scaling on its original scale, or percentile scaling after a base-10 logarithm. Each scaled
coordinate carries a pair `q05(t) < q95(t)` for every site type `t`.
