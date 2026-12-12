# Syncmer

For positive `s,d`, select an `s+d`-mer exactly when the leftmost minimum among its `d+1`
ranked `s`-mers starts at an offset in the given set. Edgar (2021) introduced syncmers; Shaw and
Yu, §2.2.2 and Definition 7, describe the open (singleton) and closed (`{0,d}`) rules. The
arbitrary offset set and scores allowing ties between distinct `s`-mers are used here.
