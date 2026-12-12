# Ball Loop

The Bayes-ball worklist with successor function `next`: remove the first scheduled visit;
drop it if its state is visited, and otherwise mark the state visited and schedule its successors
first. One unit per removed visit and one per scheduled successor; `fuel` bounds the removals.
